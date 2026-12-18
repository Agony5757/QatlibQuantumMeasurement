"""Adapt the pinned Metadata schemas to the measurement library's namespace."""

import argparse
from hashlib import sha256
import json
from functools import lru_cache
from pathlib import Path
import subprocess

from check import IMPORT

from jsonschema import Draft202012Validator

NAMESPACE = "QatlibQuantumMeasurement"
SOURCE_DIR = "metadata/schemas/v4"
NAMESPACES = {"Qatlib", "QatlibDev"}


def read(path):
    return json.loads(Path(path).read_text())


def write(path, value):
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2) + "\n")


def adapt(value):
    if isinstance(value, list):
        return [adapt(item) for item in value]
    if not isinstance(value, dict):
        return value
    result = {key: adapt(child) for key, child in value.items()}
    enum = result.get("enum", [])
    if len(enum) == 2 and all(isinstance(x, str) for x in enum) and set(enum) == NAMESPACES:
        result["enum"].append(NAMESPACE)
    if isinstance(result.get("pattern"), str):
        for old in ("(Qatlib|QatlibDev)", "(QatlibDev|Qatlib)"):
            result["pattern"] = result["pattern"].replace(old, old[:-1] + "|" + NAMESPACE + ")")
    return result


def reference_pin(reference):
    expected = read("workflow/baseline.json")["reference_metadata"]["commit"]
    current = subprocess.check_output(["git", "-C", str(reference), "rev-parse", "HEAD"], text=True).strip()
    if current != expected:
        raise SystemExit(f"metadata checkout mismatch: expected {expected}, got {current}")


def schemas(reference):
    target = Path(SOURCE_DIR)
    target.mkdir(parents=True, exist_ok=True)
    for path in sorted((reference / SOURCE_DIR).glob("*.schema.json")):
        original = read(path)
        candidate = adapt(original)
        Draft202012Validator.check_schema(candidate)
        write(target / path.name, candidate)


def stable_render_groups(modules):
    """Keep the transfer-baseline formatting batches intact and append post-transfer modules."""
    from c06_evidence import render_groups
    from verify_transfer import transfer

    source_commit = transfer()["source_commit"]
    baseline = subprocess.check_output(
        ["git", "ls-tree", "-r", "--name-only", source_commit, NAMESPACE],
        text=True,
    ).splitlines()
    module_set = set(modules)
    baseline_modules = sorted(path for path in baseline if path.endswith(".lean") and path in module_set)
    added = sorted(module_set - set(baseline_modules))
    groups = render_groups(baseline_modules)
    return groups + [added[i:i + 32] for i in range(0, len(added), 32)]


def registry(out, reference):
    from qatlib_metadata.cli import registry_file
    from qatlib_metadata.declarations import build_declaration_registry

    root = Path.cwd()
    rev = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
    build = root / ".lake/build/lib/lean"
    extra = sorted(path for path in (root / ".lake/packages").glob("*/.lake/build/lib/lean") if path.is_dir())
    modules = sorted(str(path) for path in Path(NAMESPACE).rglob("*.lean"))
    out.parent.mkdir(parents=True, exist_ok=True)
    plan = out.with_name("render-batches.json")
    write(plan, stable_render_groups(modules))
    build_declaration_registry(root, build, modules, namespace=NAMESPACE, commit=rev,
                               out=out, extra_lean_paths=extra, render_batches=plan)
    compiled = registry_file(out)
    pin_file = Path("metadata/upstream.json")
    if pin_file.is_file() and read(pin_file):
        from upstream_metadata import export_upstream

        upstream = export_upstream(reference, read("workflow/baseline.json"),
            read("lake-manifest.json"), read("metadata/manifest.json"), read(pin_file), extra)
        for key in ("declarations", "modules"):
            compiled[key].extend(upstream[key])
    return compiled


def verify_proposals(compiled):
    from qatlib_metadata.common import registry_map

    declarations, _ = registry_map(compiled)
    validator = Draft202012Validator(read("metadata/proposals/schema.json"))
    baseline = read("workflow/baseline.json")["qatlib"]
    lock = read("lake-manifest.json")
    pins = [pkg["rev"] for pkg in lock["packages"] if pkg["name"] == "Qatlib" and not pkg["inherited"]]
    if pins != [baseline]:
        raise SystemExit("Qatlib revision does not match the metadata baseline")
    from verify_transfer import transfer
    archived = transfer()["historical_proposals"]
    for path in sorted(Path("metadata/proposals").glob("*.json")):
        if path.stem == "schema":
            continue
        proposal = read(path)
        validator.validate(proposal)
        relocated = {}
        if proposal["qatlib_commit"] == archived["qatlib"]:
            if sha256(path.read_bytes()).hexdigest() != archived["records"].get(path.stem):
                raise SystemExit(f"{path}: the historical proposal does not match the original run")
            relocated = archived["module_redirects"]
        elif proposal["qatlib_commit"] != baseline:
            raise SystemExit(f"{path}: proposal Qatlib pin differs from this repository")
        bindings = [b for c in proposal["claims"] for b in c["lean"]]
        bindings.extend(d["lean"] for d in proposal["supplemental_results"])
        for c in proposal["claims"]:
            bindings.extend(c.get("partial_evidence", []))
            bindings.extend(c.get("counterevidence", []))
        for d in proposal["supplemental_results"]:
            bindings.extend(d.get("additional_lean", []))
        for b in bindings:
            d = declarations.get(b["fqn"])
            if d is None or d["module"] != relocated.get(b["module"], b["module"]):
                raise SystemExit(f"{path}: compiled public binding does not match {b['fqn']}")
    from c06_evidence import check_c06
    check_c06(declarations)
    print("METADATA_PROPOSALS_OK")


def verify_retained_reviews(compiled):
    from qatlib_metadata.common import registry_map

    manifest = read("metadata/manifest.json")
    bases = set(manifest.get("coverage_review_bases", []))
    if not bases:
        return
    receipt_path = Path("metadata/transition.json")
    if sha256(receipt_path.read_bytes()).hexdigest() != manifest["transition_sha256"]:
        raise SystemExit("Metadata transition receipt digest differs from the manifest")
    receipt = read(receipt_path)
    expected_code = next(lib["commit"] for lib in manifest["libraries"] if lib["namespace"] == NAMESPACE)
    if receipt["candidate_library_commit"] != expected_code:
        raise SystemExit("Transition receipt is for a different Lean snapshot")

    @lru_cache(maxsize=None)
    def previous(path):
        return subprocess.check_output(["git", "show", f"{receipt['base_metadata_commit']}:{path}"])

    @lru_cache(maxsize=None)
    def identical_source_closure(path):
        # The printed type can change when an unrelated FQN adds a shorter
        # name in the export environment. Compilation of the source module,
        # however, only sees its own import closure and fixed build settings.
        local = Path(path)
        if not local.is_file() or local.read_bytes() != previous(path):
            return False
        return all(identical_source_closure(dep.replace(".", "/") + ".lean")
                   for dep in IMPORT.findall(local.read_text())
                   if dep.startswith(NAMESPACE + "."))

    fixed_build_inputs = all(Path(path).read_bytes() == previous(path)
                             for path in ("lakefile.toml", "lake-manifest.json", "lean-toolchain"))
    previous_theorems = json.loads(previous("metadata/theorems.json"))
    declarations, _ = registry_map(compiled)
    from verify_transfer import check_transfer
    transferred = {row["paper"]: row["target_review_commit"] for row in check_transfer()["papers"].values()}
    reused = {}
    printed_changes = set()
    for path in sorted(Path("metadata/papers").glob("*.json")):
        paper = read(path)
        review = paper["coverage_review"]["library_commit"]
        if review == transferred.get(paper["id"]):
            continue
        if review not in bases:
            continue
        data = path.read_bytes()
        if data != previous(path):
            raise SystemExit(f"{path}: changed record cannot keep its historical review")
        for binding in paper["theorem_bindings"]:
            fqn = binding["fqn"]
            old = previous_theorems[fqn]
            new = declarations.get(fqn)
            if new is None or new["file"] != old["file"] or new["module"] != old["module"]:
                raise SystemExit(f"{path}: changed Lean binding requires review: {fqn}")
            if new["statement"] != old["statement"]:
                if not fixed_build_inputs or not identical_source_closure(new["file"]):
                    raise SystemExit(f"{path}: changed Lean binding requires review: {fqn}")
                printed_changes.add(fqn)
        reused[paper["id"]] = sha256(data).hexdigest()
    if reused != receipt["retained_papers"]:
        raise SystemExit("Transition receipt does not match the retained Paper records")
    print(f"METADATA_RETAINED_REVIEWS_OK papers={len(reused)} unchanged_source_reprints={len(printed_changes)}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reference", required=True, type=Path)
    parser.add_argument("--schemas-only", action="store_true")
    parser.add_argument("--indexes", action="store_true")
    parser.add_argument("--check-reader", action="store_true", help="check the saved browser shards against the generated indexes")
    args = parser.parse_args()
    if args.check_reader and not args.indexes:
        parser.error("--check-reader requires --indexes")
    reference_pin(args.reference)
    schemas(args.reference)
    if args.schemas_only:
        return
    compiled = registry(Path(".lake/metadata/declarations.jsonl"), args.reference)
    verify_proposals(compiled)
    if args.indexes:
        from qatlib_metadata.indexes import write_indexes
        from verify_transfer import validate_export, with_shared
        from qatlib_metadata.web_reader import generate as generate_reader

        with_shared(compiled, args.reference)
        verify_retained_reviews(compiled)
        write_indexes(Path.cwd(), compiled)
        findings = validate_export(Path.cwd(), compiled)
        if findings:
            raise SystemExit("\n".join(f"{f.code}: {f.message}" for f in findings))
        print("METADATA_V4_OK")
        reader = generate_reader(Path.cwd(), check=args.check_reader)
        print(f"METADATA_READER_OK files={reader['files']} bytes={reader['bytes']}")


if __name__ == "__main__":
    main()

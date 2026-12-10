"""Adapt the pinned Metadata schemas to the measurement library's namespace."""

import argparse
import json
from pathlib import Path
import subprocess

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


def registry(out):
    from qatlib_metadata.cli import registry_file
    from qatlib_metadata.declarations import build_declaration_registry

    root = Path.cwd()
    rev = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
    build = root / ".lake/build/lib/lean"
    extra = sorted(path for path in (root / ".lake/packages").glob("*/.lake/build/lib/lean") if path.is_dir())
    modules = sorted(str(path) for path in Path(NAMESPACE).rglob("*.lean"))
    out.parent.mkdir(parents=True, exist_ok=True)
    build_declaration_registry(root, build, modules, namespace=NAMESPACE, commit=rev,
                               out=out, extra_lean_paths=extra)
    return registry_file(out)


def verify_proposals(compiled):
    from qatlib_metadata.common import registry_map

    declarations, _ = registry_map(compiled)
    validator = Draft202012Validator(read("metadata/proposals/schema.json"))
    baseline = read("workflow/baseline.json")["qatlib"]
    lock = read("lake-manifest.json")
    pins = [pkg["rev"] for pkg in lock["packages"] if pkg["name"] == "Qatlib" and not pkg["inherited"]]
    if pins != [baseline]:
        raise SystemExit("Qatlib revision does not match the metadata baseline")
    for path in sorted(Path("metadata/proposals").glob("*.json")):
        if path.stem == "schema":
            continue
        proposal = read(path)
        validator.validate(proposal)
        if proposal["qatlib_commit"] != baseline:
            raise SystemExit(f"{path}: proposal Qatlib pin differs from this repository")
        bindings = [b for c in proposal["claims"] for b in c["lean"]]
        bindings.extend(d["lean"] for d in proposal["supplemental_results"])
        for b in bindings:
            d = declarations.get(b["fqn"])
            if d is None or d["module"] != b["module"]:
                raise SystemExit(f"{path}: compiled public binding does not match {b['fqn']}")
    print("METADATA_PROPOSALS_OK")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reference", required=True, type=Path)
    parser.add_argument("--schemas-only", action="store_true")
    parser.add_argument("--indexes", action="store_true")
    args = parser.parse_args()
    reference_pin(args.reference)
    schemas(args.reference)
    if args.schemas_only:
        return
    compiled = registry(Path(".lake/metadata/declarations.jsonl"))
    verify_proposals(compiled)
    if args.indexes:
        from qatlib_metadata.indexes import write_indexes
        from qatlib_metadata.schema import validate_tree

        write_indexes(Path.cwd(), compiled)
        findings = validate_tree(Path.cwd(), registry=compiled)
        if findings:
            raise SystemExit("\n".join(f"{f.code}: {f.message}" for f in findings))
        print("METADATA_V4_OK")


if __name__ == "__main__":
    main()

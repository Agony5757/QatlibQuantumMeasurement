"""Check this library's module inventory and compiled axiom closure."""

import argparse
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = "QatlibQuantumMeasurement"
IMPORT = re.compile(r"^(?:public )?import (?:all )?([\w.]+)\s*$", re.MULTILINE)
DECLARATION = re.compile(r"^\s*(?:(?:private|public|noncomputable)\s+)*(?:axiom|unsafe)\b", re.MULTILINE)
PROOF_PLACEHOLDER = re.compile(r"\b(?:sorry|admit)\b")
LEVELS = {"Foundations": 0, "Concepts": 1, "Papers": 2}

AUDIT = """
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut declarations := 0
  let mut modules := 0
  for modName in env.header.moduleNames, data in env.header.moduleData do
    unless (`QatlibQuantumMeasurement).isPrefixOf modName do continue
    modules := modules + 1
    for decl in data.constNames do
      declarations := declarations + 1
      let axioms ← collectAxioms decl
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"unexpected axiom '{axiomName}' in '{decl}'"
  if declarations == 0 then
    throwError "no project declarations audited"
  IO.println s!"AXIOM_AUDIT_OK modules={modules} declarations={declarations}"
"""


def inventory():
    return sorted(".".join(path.with_suffix("").parts) for path in Path(ROOT).rglob("*.lean"))


def lint(modules):
    root_imports = IMPORT.findall(Path(ROOT + ".lean").read_text())
    if root_imports != modules:
        raise SystemExit("root imports must match the sorted module inventory")
    for module in modules:
        path = Path(*module.split(".")).with_suffix(".lean")
        source = path.read_text()
        level = module.split(".")[1]
        if level not in LEVELS or not source.startswith("module\n"):
            raise SystemExit(f"{path}: use a supported library layer and a module header")
        without_comments = re.sub(r"/-.*?-/", "", source, flags=re.DOTALL)
        if DECLARATION.search(without_comments) or PROOF_PLACEHOLDER.search(without_comments):
            raise SystemExit(f"{path}: unsupported declaration or proof placeholder")
        for dep in IMPORT.findall(source):
            if dep in {"Mathlib", "Qatlib", ROOT}:
                raise SystemExit(f"{path}: use a specific import for {dep}")
            if dep.startswith(ROOT + ".") and (
                dep not in modules or LEVELS[dep.split(".")[1]] > LEVELS[level]
            ):
                raise SystemExit(f"{path}: invalid library import {dep}")
    print(f"LINT_OK modules={len(modules)}")


def audit(modules):
    with tempfile.TemporaryDirectory(prefix="axiom-audit-", dir=".lake") as folder:
        probe = Path(folder) / "Audit.lean"
        imports = "".join(f"import all {module}\n" for module in [ROOT, *modules])
        probe.write_text("module\n\nimport Lean\n" + imports + AUDIT)
        subprocess.run(["lake", "-q", "--no-build", "lean", str(probe)], check=True)


def fetch_cache(modules):
    paths = [Path(*module.split(".")).with_suffix(".lean") for module in modules]
    paths.extend(Path("verification").glob("*.lean"))
    imports = {dep for path in paths for dep in IMPORT.findall(path.read_text())}
    if any(dep.startswith(("Qatlib.", "Physlib.")) for dep in imports):
        subprocess.run(["lake", "exe", "get_cache"], check=True)
        return
    mathlib = sorted(dep for dep in imports if dep.startswith("Mathlib."))
    if mathlib:
        subprocess.run(["lake", "exe", "cache", "get", *mathlib], check=True)


def main():
    args = argparse.ArgumentParser(description=__doc__)
    checks = {"lint": lint, "audit": audit, "cache": fetch_cache}
    args.add_argument("check", choices=checks)
    checks[args.parse_args().check](inventory())


if __name__ == "__main__":
    main()

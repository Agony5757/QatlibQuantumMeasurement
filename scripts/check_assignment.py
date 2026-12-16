"""Check the two transferred groups against current source selections and registrations."""
import csv
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
from urllib.parse import unquote

ROOT = Path(__file__).resolve().parents[1]
HANDOFF = ROOT / "workflow/assigned-elsewhere.csv"
SURVEY = ROOT / "workflow/c01-survey.json"
TOKEN = re.compile(r"qa_[a-z0-9]+|(?:quant-ph/\d{7}|\d{4}\.\d{4,5})(?!\d)|10\.\d{4,9}/[^\s\"<>?#]+")
CITATIONS = {"cited_by", "citations", "references", "relations", "bibliography"}


def assignments():
    if hashlib.sha256(HANDOFF.read_bytes()).hexdigest() != "76c5c0fdf29f40c65fcc0aff188a18d11d534e3bbff5ddaee58853b8d3a2ba18":
        raise ValueError("Transferred work identities changed")
    with HANDOFF.open(encoding="utf-8", newline="") as src:
        records = list(csv.DictReader(src))
    owners = {"A25": "QatlibQuantumErrorCorrection", "C09": "QatlibQuantumDynamics"}
    if Counter(r["field"] for r in records) != {"A25": 103, "C09": 103}:
        raise ValueError("Expected 103 works per transferred group")
    result = {}
    for row in records:
        if row["owner"] != owners[row["field"]]:
            raise ValueError("Incorrect review owner")
        for field in ("arxiv_id", "qatlas_id", "doi"):
            key = row[field].strip().casefold().rstrip(".")
            if not key and field == "doi":
                continue
            if not key or key in result:
                raise ValueError(f"Missing or duplicate {field}")
            result[key] = row["owner"]
    return result


def inspect(value, owners, path):
    if isinstance(value, dict):
        for key, item in value.items():
            if key not in CITATIONS:
                inspect(key, owners, path)
                inspect(item, owners, path)
    elif isinstance(value, (list, tuple)):
        for item in value:
            inspect(item, owners, path)
    elif isinstance(value, str):
        for token in TOKEN.findall(unquote(value).casefold()):
            key = token.rstrip(".,;)]}")
            if key in owners:
                raise ValueError(f"{path}: {key} belongs to {owners[key]}")


def check(path, owners):
    if path.is_symlink():
        raise ValueError(f"Expected a regular source file: {path}")
    if path == HANDOFF:
        return
    if path == SURVEY:
        # This frozen survey cites four transferred works. None was admitted here.
        if hashlib.sha256(path.read_bytes()).hexdigest() != "d5e1197941448236b3e2974b07e3612012c7d0fe7ea15163f74962afb5feca11":
            raise ValueError("Reconcile changed historical survey references")
        return
    if path.suffix.lower() not in {".json", ".jsonl", ".csv", ".tsv"}:
        return
    with path.open(encoding="utf-8-sig", newline="") as src:
        if path.suffix.lower() == ".json":
            inspect(json.load(src), owners, path)
        elif path.suffix.lower() == ".jsonl":
            for line in src:
                if line.strip():
                    inspect(json.loads(line), owners, path)
        else:
            for row in csv.reader(src, delimiter="\t" if path.suffix.lower() == ".tsv" else ","):
                inspect(row, owners, path)


def main():
    owners = assignments()
    for key in ("workflow/c01-frozen-roster.json", "metadata/papers.json", "metadata/manifest.json"):
        if not (ROOT / key).is_file():
            raise ValueError(f"Missing required inventory: {key}")
    for directory in (ROOT / "workflow", ROOT / "metadata"):
        for path in directory.rglob("*"):
            if path.is_symlink() or path.is_file():
                check(path, owners)
    print("Checked 206 transferred works against workflow and Metadata inventories")


if __name__ == "__main__":
    main()

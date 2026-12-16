"""Read and verify the two C06 migration candidates. Admission is tracked separately."""
import argparse
import hashlib
from pathlib import Path
from fetch_papers import WORKFLOW, ROOT, load, check_paper_record, check_registry, download

MANIFEST = WORKFLOW / "c06-transfer-paper-sources.json"
DIGEST = "3d87112f995086d3cb6b6a8bc755be3920deab6d3d432755122e74bbe6c5c37a"


def roster():
    if MANIFEST.is_symlink() or hashlib.sha256(MANIFEST.read_bytes()).hexdigest() != DIGEST:
        raise ValueError("C06 transfer roster changed. Recheck the pinned identities and editions.")
    manifest = load(MANIFEST)
    if manifest["track"] != "C06" or manifest["schema_version"] != 1:
        raise ValueError("Unexpected track or schema")
    rows = manifest["papers"]
    if len(rows) != 2 or {p["paper_id"] for p in rows} != {"BuresRank16", "FidSuscQFI14"}:
        raise ValueError("Unexpected selection")
    admitted = load(WORKFLOW / "c01-frozen-roster.json")["admitted"]
    index = load(ROOT / "metadata/papers.json")
    for p in rows:
        if p["arxiv_id"] in admitted:
            raise ValueError("C06 work already included in the C01 roster")
        if any(k != p["paper_id"] and record.get("arxiv_id") == p["arxiv_id"]
               for k, record in index.items()):
            raise ValueError("Duplicate work in the domain index")
        check_paper_record(p, set(index))
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--list", action="store_true")
    mode.add_argument("--check-registry", action="store_true")
    mode.add_argument("--download", metavar="DIR", type=Path)
    args = parser.parse_args()
    rows = roster()
    if args.list:
        for p in rows:
            s = p["source"]
            print(p["paper_id"], p["qatlas_id"], s["versioned_arxiv_id"], s["sha256"],
                  p["title"], s["url"], p["source_target"], sep="\t")
    elif args.check_registry:
        check_registry(rows)
    else:
        download(rows, args.download)


if __name__ == "__main__":
    main()

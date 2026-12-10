"""Check committed Metadata indexes against the last verified snapshot."""

import hashlib
import json
from pathlib import Path

INDEXES = ("papers.json", "units.json", "theorems.json")


def main():
    events = (Path("workflow") / "events.jsonl").read_text().splitlines()
    receipt = next(
        (event for line in reversed(events)
         if (event := json.loads(line))["kind"] == "verified_metadata"),
        None,
    )
    if receipt is None:
        raise SystemExit("No verified Metadata inventory receipt")
    metadata = Path("metadata")
    for name in INDEXES:
        data = (metadata / name).read_bytes()
        expected = receipt["index_sha256"].get(name)
        if hashlib.sha256(data).hexdigest() != expected:
            raise SystemExit(f"{name} does not match Metadata run {receipt['run']}")
    print(f"METADATA_INVENTORY_RECEIPT_OK run={receipt['run']}")


if __name__ == "__main__":
    main()

"""List the selected C01 originals or retrieve their exact PDFs."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from urllib.request import Request, urlopen


ROOT = Path(__file__).resolve().parents[1]
WORKFLOW = ROOT / "workflow"
DEFAULT_WAVE = 13
CLI_VERSION = "0.34.0"
ARXIV_WORK = r"(?:[0-9]{4}\.[0-9]{4,5}|[A-Za-z][A-Za-z0-9.-]*/[0-9]{7})"
SHA256 = r"[0-9a-f]{64}"


def load(path):
    return json.loads(path.read_text(encoding="utf-8"))


def check_paper_record(paper, published):
    paper_id = paper["paper_id"]
    path = ROOT / "metadata" / "papers" / f"{paper_id}.json"
    if not path.is_file() and paper_id not in published:
        return
    record = load(path)
    source = paper["source"]
    original = record["source"]
    edition = source["versioned_arxiv_id"]
    if (
        record["id"] != paper_id
        or record["arxiv_id"] != paper["arxiv_id"]
        or record["arxiv_id"] + original["version"] != edition
        or original["url"] not in {source["url"], f"https://arxiv.org/abs/{edition}"}
        or original["sha256"] != source["sha256"]
    ):
        raise ValueError(f"{paper_id}: selected source disagrees with the Metadata Paper")


def roster(wave=None, batch=None):
    if batch is not None:
        if not re.fullmatch(r"[a-z0-9][a-z0-9-]*", batch):
            raise ValueError(f"invalid batch identifier: {batch}")
        path = WORKFLOW / f"c01-{batch}-paper-sources.json"
        if not path.is_file():
            raise ValueError(f"no C01 source manifest for batch {batch}")
        manifest = load(path)
        if manifest["schema_version"] != 1 or manifest["track"] != "C01" or manifest.get("batch") != batch:
            raise ValueError(f"{path.name}: expected schema version 1 and C01 batch {batch}")
        review_prefix = manifest["review_prefix"]
        label = f"batch {batch}"
    else:
        path = WORKFLOW / f"c01-wave{wave}-paper-sources.json"
        if not path.is_file():
            raise ValueError(f"no C01 source manifest for Wave {wave}")
        manifest = load(path)
        if manifest["schema_version"] != 1 or manifest["track"] != "C01" or manifest["wave"] != wave:
            raise ValueError(f"{path.name}: expected schema version 1 and C01 Wave {wave}")
        review_prefix = f"C01-Wave{wave}"
        label = f"Wave {wave}"
    papers = manifest["papers"]
    if not isinstance(papers, list) or not papers:
        raise ValueError(f"{path.name}: expected a nonempty selected paper list")

    admitted = load(WORKFLOW / "c01-frozen-roster.json")["admitted"]
    index = ROOT / "metadata" / "papers.json"
    published = set(load(index)) if index.is_file() else set()
    score_paths = (WORKFLOW / "source-reviews").glob(f"{review_prefix}-*-score.json")
    scores = {row["paper_id"]: row["source_sha256"] for row in map(load, score_paths)}
    ids, works, registry_ids = set(), set(), set()
    for paper in papers:
        paper_id = paper["paper_id"]
        work = paper["arxiv_id"]
        registry_id = paper["qatlas_id"]
        source = paper["source"]
        edition = source["versioned_arxiv_id"]
        digest = source["sha256"]
        if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", paper_id) or not re.fullmatch(ARXIV_WORK, work):
            raise ValueError(f"invalid Paper or arXiv ID: {paper_id}, {work}")
        registry_status = paper.get("qatlas_registry_status")
        if registry_id is None:
            if registry_status != "unhosted":
                raise ValueError(f"{paper_id}: a missing QAtlas work ID requires explicit unhosted status")
        else:
            if registry_status is not None or not re.fullmatch(r"qa_[a-z0-9]+", registry_id):
                raise ValueError(f"{paper_id}: invalid QAtlas work ID or registry status")
            if registry_id in registry_ids:
                raise ValueError(f"{paper_id}: duplicate QAtlas work ID")
            registry_ids.add(registry_id)
        if not paper["title"].strip() or not paper["source_target"].strip():
            raise ValueError(f"{paper_id}: missing title or source locator")
        if not re.fullmatch(re.escape(work) + r"v[1-9][0-9]*", edition):
            raise ValueError(f"{paper_id}: expected an explicit arXiv edition of {work}")
        if source["url"] != f"https://arxiv.org/pdf/{edition}" or not re.fullmatch(SHA256, digest):
            raise ValueError(f"{paper_id}: invalid fixed PDF URL or SHA-256")
        if paper_id in ids or work in works:
            raise ValueError(f"{paper_id}: duplicate Paper or arXiv work")
        ids.add(paper_id)
        works.add(work)
        prior_frozen = source.get("prior_frozen_sha256")
        recompiled_note = source.get("recompiled_note")
        if prior_frozen is not None:
            if not re.fullmatch(SHA256, prior_frozen) or not (
                isinstance(recompiled_note, str) and recompiled_note.strip()
            ):
                raise ValueError(f"{paper_id}: prior_frozen_sha256 requires a valid SHA-256 and recompiled_note")
            frozen_digest = prior_frozen
        else:
            if recompiled_note is not None:
                raise ValueError(f"{paper_id}: recompiled_note requires prior_frozen_sha256")
            frozen_digest = digest
        frozen = admitted.get(work)
        if frozen is None or (frozen["arxiv_work_id"], frozen["version"], frozen["source_sha256"]) != (
            work, edition, frozen_digest
        ):
            raise ValueError(f"{paper_id}: source does not match the admitted C01 work")
        if frozen["title"] != paper.get("catalogue_title", paper["title"]):
            raise ValueError(f"{paper_id}: catalogue title does not match the frozen roster")
        if paper_id in scores and scores[paper_id] != digest:
            raise ValueError(f"{paper_id}: source disagrees with the {label} review digest")
        check_paper_record(paper, published)

    # A source-only entry still participates in every download and identity check.
    pending = manifest.get("source_only", [])
    if not isinstance(pending, list) or any(not isinstance(name, str) for name in pending):
        raise ValueError(f"{path.name}: expected a list of source-only Paper IDs")
    source_only = set(pending)
    if len(source_only) != len(pending) or not source_only <= ids:
        raise ValueError(f"{path.name}: duplicate or unknown source-only Paper ID")
    for name in source_only:
        if (name in published or (ROOT / "metadata" / "papers" / f"{name}.json").exists()
                or (ROOT / "QatlibQuantumMeasurement" / "Papers" / name).exists()):
            raise ValueError(f"{name}: an implemented Paper cannot be marked source-only")
    selected = ids - source_only
    if (scores or pending) and set(scores) != selected:
        difference = sorted(selected ^ scores.keys())
        raise ValueError(f"selected Paper IDs differ from {label} source reviews: {difference}")
    return papers


def pdf_digest(path):
    with path.open("rb") as stream:
        if stream.read(5) != b"%PDF-":
            raise ValueError(f"{path.name}: invalid PDF header")
        stream.seek(0)
        return hashlib.file_digest(stream, "sha256").hexdigest()


def verify_pdf(path, expected):
    received = pdf_digest(path)
    if received != expected:
        raise ValueError(f"PDF SHA-256 mismatch: expected {expected}, received {received}")


def fetch(paper, directory):
    source = paper["source"]
    edition, expected = source["versioned_arxiv_id"], source["sha256"]
    filename = edition.replace("/", "__") + ".pdf"
    target = directory / filename
    if target.is_file():
        try:
            if pdf_digest(target) == expected:
                print(f"verified existing {edition} PDF {expected}", flush=True)
                return
        except ValueError:
            pass

    method = "qatlas parser"
    with TemporaryDirectory(dir=directory) as tmp:
        candidate = Path(tmp) / filename
        try:
            subprocess.run(["qatlas", "parser", edition, "-o", tmp], check=True, timeout=120)
            verify_pdf(candidate, expected)
        except (OSError, ValueError, subprocess.SubprocessError) as exc:
            print(f"{edition}: qatlas parser verification failed ({exc}); trying {source['url']}",
                  file=sys.stderr, flush=True)
            method = "fixed arXiv URL"
            request = Request(source["url"], headers={"User-Agent": "QatlibQuantumMeasurement-paper-sources/1.0"})
            with urlopen(request, timeout=60) as response, candidate.open("wb") as output:
                shutil.copyfileobj(response, output)
            verify_pdf(candidate, expected)
        candidate.replace(target)
    print(f"verified downloaded {edition} PDF {expected} via {method}", flush=True)


def download(papers, directory):
    version = subprocess.check_output(["qatlas", "--version"], text=True, timeout=15).strip()
    if version != f"qatlas {CLI_VERSION}":
        raise ValueError(f"expected qatlas-cli=={CLI_VERSION}, found {version}")
    directory.mkdir(parents=True, exist_ok=True)
    failures = []
    for paper in papers:
        edition = paper["source"]["versioned_arxiv_id"]
        try:
            fetch(paper, directory)
        except (OSError, ValueError, subprocess.SubprocessError) as exc:
            failures.append(edition)
            print(f"failed {edition}: {exc}", file=sys.stderr, flush=True)
    if failures:
        raise ValueError(f"{len(failures)}/{len(papers)} editions failed: {', '.join(failures)}")


def check_registry(papers):
    missing = []
    for paper in papers:
        registry_id = paper["qatlas_id"]
        if registry_id is None:
            missing.append(paper["paper_id"])
            continue
        command = ["qatlas", "paper", "get", "metadata", registry_id, "--quiet-notes"]
        entry = json.loads(subprocess.check_output(command, timeout=45))
        if (entry["paper_id"], entry["arxiv_id"]) != (registry_id, paper["arxiv_id"]):
            raise ValueError(f"{paper['paper_id']}: QAtlas registry identity mismatch")
        print(paper["paper_id"], entry["paper_id"], entry["arxiv_id"], entry["title"], sep="\t")
    if missing:
        raise ValueError(f"QAtlas work ID pending for {len(missing)}/{len(papers)} papers: {', '.join(missing)}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    selector = parser.add_mutually_exclusive_group()
    selector.add_argument("--wave", type=int, default=None,
                          help=f"select a checked-in C01 wave manifest (default: {DEFAULT_WAVE})")
    selector.add_argument("--batch", type=str, default=None,
                          help="select a checked-in C01 batch manifest (e.g. batch2-w08-01)")
    modes = parser.add_mutually_exclusive_group(required=True)
    modes.add_argument("--list", action="store_true", help="check and list the selected originals")
    modes.add_argument("--download", metavar="DIR", type=Path, help="retrieve the frozen PDFs into DIR")
    modes.add_argument("--check-registry", action="store_true", help="check work IDs with a QAtlas login")
    args = parser.parse_args()
    try:
        wave = DEFAULT_WAVE if args.wave is None and args.batch is None else args.wave
        papers = roster(wave=wave, batch=args.batch)
        if args.list:
            print("Paper ID\tQAtlas ID or status\tarXiv edition\tSHA-256\tPDF title\tPDF URL\tReading locator"
                  "\tFrozen catalogue title if different")
            for paper in papers:
                source = paper["source"]
                registry = paper["qatlas_id"] or paper["qatlas_registry_status"]
                print(
                    paper["paper_id"], registry, source["versioned_arxiv_id"], source["sha256"],
                    paper["title"], source["url"], paper["source_target"], paper.get("catalogue_title", ""), sep="\t",
                )
        elif args.check_registry:
            check_registry(papers)
        else:
            download(papers, args.download)
    except (OSError, ValueError, KeyError, TypeError, subprocess.SubprocessError) as exc:
        parser.exit(1, f"Paper source check failed: {exc}\n")


if __name__ == "__main__":
    main()

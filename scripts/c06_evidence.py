"""Check lossless C06 proposal, claim and registry links, including negative evidence."""
from hashlib import sha256
import json
from pathlib import Path

PAPERS = ("BuresRank16", "FidSuscQFI14")


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def grouped(items):
    rows = {item["id"]: item for item in items}
    require(len(rows) == len(items), "duplicate item")
    return rows


def check_records(paper, proposal, review, declarations):
    pid = paper["id"]
    require(pid in PAPERS and pid == review["paper_id"], "wrong paper")
    version = proposal["paper_id"]
    require(paper["source"]["url"] == proposal["source"]["url"] == "https://arxiv.org/pdf/" + version
            and version.startswith(paper["arxiv_id"] + "v"), "wrong fixed edition")
    require(paper["source"]["sha256"] == proposal["source"]["sha256"] == review["source_sha256"],
            "different source")
    require(review["library_commit"] == paper["coverage_review"]["library_commit"], "review SHA")
    require(paper["coverage_review"]["status"] == "reviewed", "review absent")
    require(proposal["state"] == "partial" and proposal["validation"]["status"] == "passed", "status")
    expected = {r["fqn"]: r for r in paper["theorem_bindings"]}
    require(len(expected) == len(paper["theorem_bindings"]), "duplicate FQN")
    observed = set()

    def verify(entries, keys):
        require({r["fqn"] for r in entries} == keys and len(keys) == len(entries), "lost binding")
        for entry in entries:
            name = entry["fqn"]
            actual = declarations[name]
            require(all(actual.get(k) == entry[k] for k in ("module", "statement", "note")),
                    "proposal differs from compiled signature or documentation")
            observed.add(name)

    claims = grouped(paper["claims"])
    views = grouped(proposal["claims"])
    errors = grouped(paper["errata"])
    math = review["dimensions"]["math"]["claims"]
    require(claims.keys() == views.keys() == math.keys(), "omitted source claim")
    for cid, source in claims.items():
        c = views[cid]
        require(all(source[k] == c[k] for k in ("locator", "statement")), "different source claim")
        names = {n for n, entry in expected.items() if cid in entry["claims"]}
        require(names == math[cid]["evidence"].keys(), "score input drops supporting evidence")
        errata = sorted(k for k, e in errors.items() if cid in e["claims"])
        require(c.get("errata", []) == errata, "erratum linkage")
        if errata:
            require(c["status"] == "open" and not c["lean"] and not c.get("partial_evidence"),
                    "a refutation is not a proof")
            verify(c["counterevidence"], names)
        elif math[cid]["extent"] == "full":
            require(c["status"] == "proved" and not c.get("partial_evidence")
                    and not c.get("counterevidence"), "wrong full status")
            verify(c["lean"], names)
        else:
            require(c["status"] == "open" and not c["lean"] and not c.get("counterevidence"),
                    "open claim promoted")
            verify(c.get("partial_evidence", []), names)
        if c["status"] == "open":
            require(bool(c["gap"].strip()), "missing obligation")
    supplements = grouped(paper["supplemental_results"])
    extra = grouped(proposal["supplemental_results"])
    require(supplements.keys() == extra.keys(), "supplement coverage")
    for sid, result in extra.items():
        names = {n for n, entry in expected.items() if sid == entry.get("supplemental")}
        verify([result["lean"], *result.get("additional_lean", [])], names)
    for err in errors.values():
        require(err["classification"] == "counterexample" and err["assessment"]["status"] == "confirmed",
                "erratum classification")
        for e in err["lean_evidence"]:
            name = e["fqn"]
            require(name in expected and declarations[name]["file"] == e["file"]
                    and set(expected[name]["claims"]).intersection(err["claims"]), "erratum witness")
    require(observed == expected.keys(), "unlinked FQN")
    coverage = paper["coverage_claims"]
    require(set(coverage) == {"math", "circuit", "resource", "asymptotic"}, "dimension coverage")
    require({c["fqn"] for c in coverage["math"]["covered_by"]}
            == {n for n, e in expected.items() if e["claims"]}, "mismatched mathematical evidence")
    for dim in ("asymptotic", "circuit", "resource"):
        require(coverage[dim] == {"rank": "not_applicable", "reason": review["dimensions"][dim]["reason"]}
                and not any(dim in c["aspects"] for c in claims.values()), "unjustified N/A")
    return len(observed)


def render_groups(sources):
    """Retain the prior formatting batches and export both transfer modules together."""
    transferred = {
        "QatlibQuantumMeasurement/Papers/BuresRank16/MainResults/RankChange.lean",
        "QatlibQuantumMeasurement/Papers/FidSuscQFI14/MainResults/DensityDerivative.lean",
    }
    require(len(set(sources)) == len(sources) and transferred <= set(sources), "module inventory")
    previous = sorted(set(sources) - transferred)
    return [previous[i:i + 32] for i in range(0, len(previous), 32)] + [sorted(transferred)]


def review_hash(paper, review):
    """Bind the source review, citations, errata and published coverage to the verified records."""
    data = json.dumps([paper, review], sort_keys=True, ensure_ascii=False, separators=(",", ":"))
    return sha256(data.encode()).hexdigest()


def check_transfer(paper, review, row):
    primary = row["primary_source_review"]
    require(primary["kind"] == "original_research" and primary["locator"].strip()
            and primary["reason"].strip(), "primary research evidence missing")
    original = grouped(paper["claims"]).get(primary["primary_claim"])
    require(original and original["locator"].strip() and original["statement"].strip(),
            "locate the original result")
    require(review_hash(paper, review) == row["review_sha256"], "repeat the C06 review")
    dimensions = {dim: assess["rank"] for dim, assess in paper["coverage_claims"].items()}
    require(dimensions == row["domain_dimensions"], "stale coverage")
    for key in ("target_file", "consumer"):
        path = Path(row[key])
        require(not path.is_absolute() and ".." not in path.parts and path.is_file(), "scope")
        digest_field = "target_sha256" if key == "target_file" else "consumer_sha256"
        require(sha256(path.read_bytes()).hexdigest() == row[digest_field], "recheck source or consumer")


def check_c06(declarations):
    def read(path):
        return json.loads(Path(path).read_text(encoding="utf-8"))
    frozen = read("workflow/source-reviews/C06-transfer.json")["papers"]
    count = 0
    for pid in PAPERS:
        paper = read(f"metadata/papers/{pid}.json")
        review = read(f"workflow/source-reviews/C06-{pid}-score.json")
        check_transfer(paper, review, frozen[pid])
        count += check_records(paper, read(f"metadata/proposals/{pid}.json"), review, declarations)
    print(f"C06_EVIDENCE_OK bindings={count}")

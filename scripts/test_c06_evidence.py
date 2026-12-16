"""Regression tests for imported C06 claims. Use the generated index only in unit tests."""
import copy
import json
from pathlib import Path
import unittest

from c06_evidence import check_records, check_transfer, render_groups, review_hash


def read(name):
    return json.loads(Path(name).read_bytes())


class C06Evidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.entries = read("metadata/theorems.json")
        cls.frozen = read("workflow/source-reviews/C06-transfer.json")["papers"]

    def inputs(self, pid):
        return (read(f"metadata/papers/{pid}.json"), read(f"metadata/proposals/{pid}.json"),
                read(f"workflow/source-reviews/C06-{pid}-score.json"))

    def test_full_retention(self):
        for pid, size in [("FidSuscQFI14", 16), ("BuresRank16", 20)]:
            paper, proposal, review = self.inputs(pid)
            self.assertEqual(check_records(paper, proposal, review, self.entries), size)
            self.assertEqual(review_hash(paper, review), self.frozen[pid]["review_sha256"])

    def test_open_claim_cannot_be_promoted(self):
        paper, proposal, review = self.inputs("BuresRank16")
        claim = next(c for c in proposal["claims"] if c["id"] == "c005")
        claim["status"] = "proved"
        claim["lean"] = claim.pop("partial_evidence")
        with self.assertRaises(ValueError):
            check_records(paper, proposal, review, self.entries)

    def test_secondary_material_cannot_replace_original(self):
        paper, _, review = self.inputs("BuresRank16")
        claimed = copy.deepcopy(self.frozen["BuresRank16"])
        check_transfer(paper, review, claimed)
        claimed["primary_source_review"]["kind"] = "review"
        with self.assertRaises(ValueError):
            check_transfer(paper, review, claimed)

    def test_supplement_cannot_replace_primary_claim(self):
        paper, _, review = self.inputs("BuresRank16")
        claimed = copy.deepcopy(self.frozen["BuresRank16"])
        claimed["primary_source_review"]["primary_claim"] = "s001"
        with self.assertRaises(ValueError):
            check_transfer(paper, review, claimed)

    def test_missing_second_supplemental_binding(self):
        paper, proposal, review = self.inputs("BuresRank16")
        del proposal["supplemental_results"][0]["additional_lean"]
        with self.assertRaises(ValueError):
            check_records(paper, proposal, review, self.entries)

    def test_counterexample_cannot_be_promoted(self):
        paper, proposal, review = self.inputs("FidSuscQFI14")
        claim = next(c for c in proposal["claims"] if c["id"] == "c006")
        claim["status"] = "proved"
        claim["lean"] = claim.pop("counterevidence")
        with self.assertRaises(ValueError):
            check_records(paper, proposal, review, self.entries)

    def test_misplaced_counterexample(self):
        paper, proposal, review = self.inputs("FidSuscQFI14")
        paper["errata"][0]["lean_evidence"][0]["file"] = "different.lean"
        with self.assertRaises(ValueError):
            check_records(paper, proposal, review, self.entries)

    def test_corrupted_signature(self):
        paper, proposal, review = self.inputs("BuresRank16")
        proposal["supplemental_results"][0]["lean"]["statement"] += " changed"
        with self.assertRaises(ValueError):
            check_records(paper, proposal, review, self.entries)

    def test_unreviewed_grade_or_missing_reference(self):
        paper, _, review = self.inputs("BuresRank16")
        for kind in ("grade", "relation"):
            changed = copy.deepcopy(paper)
            if kind == "grade":
                changed["coverage_claims"]["math"]["rank"] = "C+"
            else:
                changed["relations"].pop()
            self.assertNotEqual(review_hash(changed, review), self.frozen["BuresRank16"]["review_sha256"])

    def test_partition_includes_all_sources_before_and_after(self):
        sources = sorted(str(p) for p in Path("QatlibQuantumMeasurement").rglob("*.lean"))
        groups = render_groups(sources)
        self.assertEqual(sorted(x for group in groups for x in group), sources)
        self.assertTrue(all(0 < len(group) <= 32 for group in groups))
        self.assertEqual(len(groups[-1]), 2)
        self.assertTrue(all("/BuresRank16/" in p or "/FidSuscQFI14/" in p for p in groups[-1]))
        with self.assertRaises(ValueError):
            render_groups(sources + [sources[0]])


if __name__ == "__main__":
    unittest.main()

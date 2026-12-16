"""Regression checks for nested source locks, aliases and historical references."""
import json
from pathlib import Path
import tempfile
import unittest

import check_assignment as gate


class AssignmentTests(unittest.TestCase):
    def setUp(self):
        self.owners = gate.assignments()

    def test_aliases(self):
        for v in ("1810.02260", "https://arxiv.org/pdf/1810.02260v1.pdf",
                  "https://doi.org/10.1103/PhysRevA.98.042132.",
                  "qa_01m0qv7bf22kentz4bypqrte09", "quant-ph/0603076v2"):
            with self.subTest(v=v), self.assertRaisesRegex(ValueError, "QatlibQuantumDynamics"):
                gate.inspect({"admitted": {v: {}}}, self.owners, "probe")

    def test_unrelated_and_cited(self):
        gate.inspect({"arxiv_id": "1205.5479", "relations": [{"arxiv_id": "1810.02260"}]}, self.owners, "probe")

    def test_new_selection(self):
        with tempfile.TemporaryDirectory() as d:
            for suffix, text in (
                ("json", json.dumps({"papers": [{"source": {"url": "https://arxiv.org/abs/2404.16728v1"}}]})),
                ("csv", "qatlas_id\nqa_01m0qvg14ps76tkqbh3exe6kq5\n"),
                ("jsonl", '{"paper_id":"2404.16728v1"}\n'),
                ("tsv", "field\tarxiv_id\nA25\t2404.16728\n"),
            ):
                p = Path(d) / ("new-intake." + suffix)
                p.write_text(text, encoding="utf-8")
                with self.subTest(suffix=suffix), self.assertRaisesRegex(ValueError, "QatlibQuantumErrorCorrection"):
                    gate.check(p, self.owners)


if __name__ == "__main__":
    unittest.main()

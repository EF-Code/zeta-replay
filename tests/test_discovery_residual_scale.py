import json
from pathlib import Path
import unittest

from discovery import residual_pool as pool, residual_scale as s, staged_gate as g


class ResidualScaleTests(unittest.TestCase):
    def test_spans_and_source_proof_are_separate(self):
        lines = ["example (p : Prop)", "    (h : p) : p := by", "  exact h", "", "def foo := 1",
                 "", "theorem later : True := by trivial"]
        self.assertEqual(list(pool.spans(lines)), [(1, 3), (7, 7)])
        stmt, proof = pool.parse(lines, 1, 3)
        self.assertIn("(h : p) : p", stmt)
        self.assertNotIn("exact", stmt)
        self.assertEqual(proof, "  exact h")

    def test_frozen_file_is_larger_and_does_not_reuse_exact_source_ranges(self):
        d = json.loads((s.ROOT / "pool.json").read_text())
        prev = [json.loads(p.read_text()) for p in (g.MANIFEST, g.prior.MANIFEST)]
        def keys(manifest):
            return {(src["path"], row["lines"][0])
                    for src in manifest["sources"] for row in src["goals"]}
        self.assertEqual(len(keys(d)), d["planned_count"])
        self.assertGreaterEqual(d["planned_count"], 100)
        self.assertTrue(all(keys(d).isdisjoint(keys(p)) for p in prev))
        self.assertEqual(len({r["family"] for r in d["sources"]}), 5)

    def test_selection_uses_no_candidate_outcomes(self):
        rows = [
            {"id":"a","family":"f","state":"baseline_pass"},
            {"id":"b","family":"f","state":"excluded"},
            {"id":"c","family":"f","state":"residual"},
        ]
        arm = {k:{"solved":False} for k in s.POLICIES}
        arm["retrieved"]["solved"] = True
        out = s.summarize(rows,[{"id":"c","arms":arm}])
        self.assertEqual(out["all"]["eligible"], 2)
        self.assertEqual(out["all"]["paired"]["direct"], {"wins":1,"losses":0})

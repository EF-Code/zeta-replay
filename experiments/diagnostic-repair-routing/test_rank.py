import json
import unittest
from pathlib import Path
from pilot import CANDIDATES, HELD, canonical_rows, digest
from rank import HELD_SHA, norm, split_top, route, syntax_first

def slate(proposal):
    return {k:v for k,v in CANDIDATES.items() if v != proposal}

class RankingTests(unittest.TestCase):
    def test_frozen_cohort(self):
        self.assertEqual(digest(canonical_rows(HELD)),HELD_SHA)
        self.assertEqual(sum(row[-1] for row in HELD),16)
        self.assertEqual(len(HELD),24)
        self.assertEqual(len({row[0] for row in HELD}),24)

    def test_top_level_operator(self):
        self.assertEqual(split_top("(P ∧ Q) ∧ R","∧"),("(P ∧ Q)","R"))
        self.assertEqual(norm(" ( P ∧ Q ) "), "P ∧ Q")
        self.assertIsNone(split_top("P (x = y)","="))

    def test_calibration_route(self):
        rows = json.loads(Path(__file__).with_name("calibration.json").read_text())
        expected=["symmetry","left","apply","rewrite_reverse"]
        for row,category in zip(rows,expected):
            with self.subTest(row=row["case"]):
                p = row["candidate"]
                ranking, detected = route(p,row["initial"]["diagnostic"],slate(p))
                self.assertEqual((ranking[0],detected),(category,category))
                self.assertEqual(set(ranking),set(slate(p)))

    def test_abstain(self):
        for p in ("exact h","rw [h]; assumption"):
            for diagnostic in ("","timeout","unknown diagnostic"):
                ranking, selected=route(p,diagnostic,slate(p))
                self.assertEqual(ranking,syntax_first(p,slate(p)))
                self.assertIsNone(selected)

    def test_unsupported_mismatch(self):
        ranking,selected=route("exact h",
             "has type\n  x = y\nbut is expected to have type\n  z = x\n'zr_case'",
             slate("exact h"))
        self.assertIsNone(selected)
        self.assertEqual(ranking,syntax_first("exact h",slate("exact h")))

    def test_results_consistency(self):
        data=json.loads(Path(__file__).with_name("results.json").read_text())
        for row in data["rows"]:
            candidate_set=set(row["repairs"])
            self.assertEqual(set(row["diagnostic_order"]),candidate_set)
            self.assertEqual(set(row["syntax_order"]),candidate_set)
            self.assertFalse(row["initial"]["accepted"])
            for rec in list(row["repairs"].values())+[row["generic"]]:
                if rec["verified"]:
                    self.assertTrue(row["true"])
                    self.assertTrue(rec["accepted"])
                    self.assertTrue(rec["replay"]["accepted"])
                    self.assertNotIn("sorry",rec["certificate"])
    
if __name__ == "__main__":
    unittest.main()

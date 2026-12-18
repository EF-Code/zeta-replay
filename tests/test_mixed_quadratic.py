import json
from math import isqrt
from pathlib import Path
import unittest

from discovery import conjecture_triage, mixed_quadratic as mixed

DATA = Path(__file__).resolve().parents[1] / "experiments/mixed-quadratic"


def has_solution(a, b, c, n):
    """Independent reference: iterate y, solve the quadratic in x exactly."""
    dy = 4*a*c-b*b
    ymax = isqrt((4*a*n)//dy)
    for y in range(-ymax,ymax+1):
        delta = 4*a*n-dy*y*y
        if delta >= 0:
            s = isqrt(delta)
            if s*s == delta and any((-b*y+t) % (2*a) == 0 for t in (-s,s)):
                return True
    return False


class MixedQuadraticTests(unittest.TestCase):
    def test_split_freezes_distinct_discriminants_and_constants(self):
        raw = (DATA/"candidates.json").read_text()
        rows = json.loads(raw)
        self.assertEqual(raw, conjecture_triage.encode(list(mixed.candidates())))
        self.assertEqual(len(rows),len({r["id"] for r in rows}))
        self.assertEqual(len(rows),48)
        self.assertEqual(len({b*b-4*a*c for a,b,c in mixed.FORMS}),4)
        self.assertTrue(all(r["b"]**2-4*r["a"]*r["c"] not in
                            {-4,-8,-12,-24} and r["n"]>300 for r in rows))

    def test_unsupported_forms(self):
        for args in ((1,2,1,10),(1,3,1,10),(1,0,1,10),(1,1,1,501)):
            with self.assertRaises(ValueError):
                mixed.bounds(*args)

    def test_full_cohort_against_independent_integer_root_solver(self):
        report = json.loads((DATA/"results.json").read_text())
        self.assertEqual(report["summary"]["candidate_sha256"], conjecture_triage.digest(
            (DATA/"candidates.json").read_bytes()))
        for row in report["rows"]:
            with self.subTest(row=row["id"]):
                self.assertIn(row["verdict"],{"proved","refuted"})
                self.assertEqual(row["verdict"]=="refuted", has_solution(
                    *(row[k] for k in ("a","b","c","n"))))
                if row["baseline"]=="unresolved":
                    self.assertTrue(row["box"]["accepted"])
        self.assertFalse(report["summary"]["false_control"]["accepted"])

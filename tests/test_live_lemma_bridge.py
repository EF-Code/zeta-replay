"""Fixed-corpus retrieval and equal-width control regressions."""
import importlib.util
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1] / "experiments" / "live-lemma-bridge"
spec = importlib.util.spec_from_file_location("zeta_live_bridge", ROOT / "run.py")
live = importlib.util.module_from_spec(spec)
with patch.object(sys, "path", [str(ROOT), *sys.path]):
    spec.loader.exec_module(live)


class LiveBridgeProtocol(unittest.TestCase):
    def test_ranking_uses_elaborated_operations_and_is_order_independent(self):
        q = {"name": "ignored", "all": ["Nat", "Nat.gcd", "Dvd.dvd"], "goal": ["Dvd.dvd"]}
        rows = [{"name": "Nat.a", "all": ["Nat", "Nat.gcd", "Dvd.dvd"], "goal": ["Dvd.dvd"]},
                {"name": "Nat.b", "all": ["Nat", "Nat.gcd"], "goal": ["Nat.gcd"]}]
        self.assertEqual([r["name"] for r in live.rank(rows[::-1], q)], ["Nat.a", "Nat.b"])
        shuffled = q | {"name": "irrelevant-proof-reference"}
        self.assertEqual(live.rank(rows, shuffled), live.rank(rows[::-1], q))

    def test_frozen_cohort_and_nonoverlapping_controls(self):
        frozen = json.loads((ROOT / "rankings.json").read_bytes())
        self.assertEqual(frozen["cohort_sha256"], live.digest(ROOT / "cohort.py"))
        self.assertEqual(len({x[0] for x in live.CASES}), 24)
        self.assertEqual(len(frozen["rows"]), 24)
        for row in frozen["rows"]:
            self.assertEqual(len(set(row["top_six"])), 6)
            self.assertTrue(all(live.IDENT.fullmatch(n) for n in row["top_six"]))
            self.assertFalse(set(row["top_six"][:3]) & set(row["top_six"][3:]))

    def test_baseline_is_first_and_shared(self):
        case = live.CASES[0]
        self.assertTrue(live.body_for(case, ["List.mem_map"]).startswith(live.body_for(case, [])))
        self.assertIn("apply List.mem_map", live.body_for(case, ["List.mem_map"]))


if __name__ == "__main__":
    unittest.main()

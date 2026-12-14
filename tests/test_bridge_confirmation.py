"""Protect the independently frozen confirmation manifest."""
from collections import Counter
import hashlib
import json
from pathlib import Path
import unittest

EXP = Path(__file__).resolve().parents[1] / "experiments"


class BridgeConfirmation(unittest.TestCase):
    def test_cohort_is_frozen_and_disjoint_by_id(self):
        path = EXP / "bridge-confirmation"
        f = json.loads((path / "rankings.json").read_bytes())
        prior = json.loads((EXP / "live-lemma-bridge" / "rankings.json").read_bytes())
        self.assertEqual(f["cohort_sha256"], hashlib.sha256((path / "cohort.py").read_bytes()).hexdigest())
        self.assertEqual(len({r["id"] for r in f["rows"]}), 24)
        self.assertFalse({r["id"] for r in f["rows"]} & {r["id"] for r in prior["rows"]})
        self.assertEqual(Counter(r["family"] for r in f["rows"]),
                         {"array": 6, "option": 6, "list": 6, "nat": 6})
        self.assertEqual(f["declarations"], prior["declarations"])

    def test_wider_arm_preserves_the_frozen_candidates(self):
        path = EXP / "bridge-confirmation"
        initial = json.loads((path / "rankings.json").read_bytes())
        wider = json.loads((path / "width-rankings.json").read_bytes())
        self.assertEqual(initial["cohort_sha256"], wider["cohort_sha256"])
        self.assertEqual([(r["id"], r["top_six"]) for r in initial["rows"]],
                         [(r["id"], r["top_six"]) for r in wider["rows"]])
        for row in wider["rows"]:
            self.assertEqual(len(set(row["top_six"] + row["next_six"])), 12)


if __name__ == "__main__":
    unittest.main()

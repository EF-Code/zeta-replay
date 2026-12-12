import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from discovery import rank

ROOT = Path(__file__).resolve().parents[1]


class ConjectureRankTests(unittest.TestCase):
    def test_fit_uses_complement_labels_only(self):
        cards = rank.train_catalog()
        archive = json.loads(rank.transfer.SOURCE.read_text())["cold"]
        gold = rank.labels_from_file(archive, cards)
        self.assertEqual((len(cards), len(gold)), (17, 3))
        with self.assertRaises(ValueError):
            rank.labels_from_file(archive, rank.frame_catalog())

    def test_rankings_charge_identical_probe_budgets(self):
        cards = rank.frame_catalog()
        probes = rank.PROBES["two"]
        orig = list(cards)
        order = rank.rank(cards, probes, [0] * len(rank.design(cards[0], probes)))
        for permutation in order.values():
            self.assertCountEqual(permutation, cards)
            misses = [sum(c.mismatch(w) for w in probes) for c in permutation]
            self.assertEqual(misses, sorted(misses))
        self.assertEqual(orig, cards)

    @unittest.skipUnless(os.environ.get("LEAN_BIN"), "set LEAN_BIN to exercise Lean")
    def test_fresh_lean_and_matched_budget_reproduction(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "run"
            subprocess.run([sys.executable, "-m", "discovery.rank", "--lean",
                            os.environ["LEAN_BIN"], "--out", str(out)], cwd=ROOT,
                           check=True, capture_output=True)
            report = json.loads((out / "run.json").read_text())
            self.assertEqual(len(report["fresh_refutations"]), 12)
            self.assertEqual(rank.digest(out / "FrameCertificates.lean"), report["fresh_certificate_sha256"])
            fresh = report["panels"]["two"]["families"]["framedPath"]
            self.assertEqual(len(fresh["gold"]), 3)
            self.assertEqual(fresh["checks_per_arm"], 30)
            self.assertEqual(fresh["rankings"]["degree_rule"]["yield"]["3"], 3)
            self.assertEqual(fresh["rankings"]["learned"]["yield"]["3"], 2)

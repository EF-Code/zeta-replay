import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from discovery import rank
from discovery import select_probes as selection

ROOT = Path(__file__).resolve().parents[1]


class ProbeSelectionTests(unittest.TestCase):
    def test_source_policy_and_exhaustive_pair_controls(self):
        cards = rank.train_catalog()
        raw = json.loads(selection.transfer.SOURCE.read_text())["cold"]
        pair, scores = selection.select(cards, rank.labels_from_file(raw, cards))
        self.assertEqual(len(scores), 6)
        self.assertEqual(pair, ("D", "R"))
        self.assertEqual(scores[pair], 10)

    def test_routed_comparison_budget_and_blind_spot(self):
        cards = selection.weave_catalog()
        for c in cards:
            self.assertEqual(len(selection.routed_pair(c)), 2)
        alias = next(c for c in cards if c.key == "weave_area_triangle_right_tail")
        self.assertFalse(any(alias.mismatch(w) for w in selection.POOL))
        self.assertTrue(alias.mismatch("DDD"))

    @unittest.skipUnless(os.environ.get("LEAN_BIN"), "set LEAN_BIN to exercise Lean")
    def test_reproduce_selected_and_routed_policies(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "run"
            subprocess.run([sys.executable, "-m", "discovery.select_probes", "--lean",
                            os.environ["LEAN_BIN"], "--out", str(out)],
                           cwd=ROOT, check=True, capture_output=True)
            data = json.loads((out / "run.json").read_text())
            self.assertEqual(len(data["fresh_positive"]), 3)
            self.assertEqual(len(data["fresh_refuted"]), 15)
            self.assertEqual(rank.digest(out/"WeaveCertificates.lean"),
                             data["fresh_certificate_sha256"])
            self.assertEqual(data["panels"]["source_two"]["archive_yield_at_3"], 8)
            self.assertEqual(data["panels"]["routed_two_exploratory"]["archive_yield_at_3"], 9)

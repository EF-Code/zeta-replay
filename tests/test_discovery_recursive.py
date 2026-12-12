import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from discovery import recursive as r

ROOT = Path(__file__).resolve().parents[1]


class RecursiveTrainingTests(unittest.TestCase):
    def test_gate_needs_strict_gain_without_family_regression(self):
        self.assertFalse(r.decide({"a":1,"b":1},{"a":1,"b":1})[0])
        self.assertFalse(r.decide({"a":1,"b":1},{"a":3,"b":0})[0])
        self.assertTrue(r.decide({"a":1,"b":1},{"a":2,"b":1})[0])

    def test_gate_rejects_reused_transform_and_unverified_training(self):
        with self.assertRaises(ValueError):
            r.frozen_split((((("D",""),), (("D",""),)),))
        fam = r.Family("D","")
        c = r.Conjecture(fam,"rights",1,0,0)
        with self.assertRaisesRegex(ValueError,"unverified"):
            r.learn([0]*r.WIDTH,{c.key:(c,{"status":"unknown"})},{fam})
        with self.assertRaisesRegex(ValueError,"leakage"):
            r.learn([0]*r.WIDTH,{c.key:(c,{"status":"proved"})},set())

    @unittest.skipUnless(os.environ.get("LEAN_BIN"), "set LEAN_BIN to exercise Lean")
    def test_lineage_content_hashes_and_matched_budgets(self):
        with tempfile.TemporaryDirectory() as temp:
            out = Path(temp)/"run"
            subprocess.run([sys.executable,"-m","discovery.recursive","--out",str(out),
                            "--lean",os.environ["LEAN_BIN"]],cwd=ROOT,check=True,
                           capture_output=True)
            report = json.loads((out/"run.json").read_text())
            hashes = [report["manifest"],report["certificates"],report["active"]]
            allowed, blocked = set(),set()
            for episode,(disc,held) in zip(report["rounds"],r.SPLITS,strict=True):
                allowed.update(r.Family(*x).name for x in disc)
                blocked.update(r.Family(*x).name for x in held)
                hashes.extend([episode["parent"],episode["candidate"],episode["training"]])
                self.assertGreater(episode["max_abs_weight_change"],0)
                self.assertEqual(len(episode["parent_queries"]),len(episode["candidate_queries"]))
                self.assertEqual(len(episode["parent_queries"]),len(held)*len(r.FIELDS)*r.HOLDOUT_TOP)
                candidate = json.loads((out/episode["candidate"]["file"]).read_bytes())
                self.assertEqual(candidate["parent_sha256"],episode["parent"]["sha256"])
                self.assertEqual(candidate["training_sha256"],episode["training"]["sha256"])
                examples = json.loads((out/episode["training"]["file"]).read_bytes())
                self.assertTrue(all(e["family"] in allowed and e["family"] not in blocked
                                    for e in examples))
                self.assertTrue(all(e["status"] in {"proved","refuted"} for e in examples))
                expected = episode["candidate"] if episode["promoted"] else episode["parent"]
                self.assertEqual(episode["incumbent_after"],expected)
            self.assertEqual(report["rounds"][1]["parent"],report["rounds"][0]["incumbent_after"])
            for h in hashes:
                self.assertEqual(r.digest((out/h["file"]).read_bytes()),h["sha256"])

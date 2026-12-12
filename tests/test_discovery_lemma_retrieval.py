import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from discovery import lemma_retrieval as r

ROOT=Path(__file__).resolve().parents[1]


class LemmaRetrievalTests(unittest.TestCase):
    def test_generic_rank_prefers_shared_lhs_head_and_carrier(self):
        rows=[
            {"name":"List.z_nat","lhs":["List.sum","List.replicate","Nat"],"head":"List.sum"},
            {"name":"List.a_int","lhs":["List.sum","List.replicate","Int"],"head":"List.sum"},
            {"name":"List.a_nat","lhs":["List.replicate","Nat"],"head":"List.replicate"},
        ]
        self.assertEqual(r.ordered(rows,("List.sum","List.replicate","Nat"))[0],"List.z_nat")

    def test_generated_scripts_only_accept_qualified_identifiers(self):
        with self.assertRaises(ValueError):
            r.tactic("rectangleWork",(0,3,2),["List.sum_replicate_nat]\n#eval 1"],"bad")

    @unittest.skipUnless(os.environ.get("LEAN_BIN"),"set LEAN_BIN to exercise Lean")
    def test_recovery_and_no_false_control_promotion(self):
        with tempfile.TemporaryDirectory() as tmp:
            out=Path(tmp)/"run"
            subprocess.run([sys.executable,"-m","discovery.lemma_retrieval","--lean",os.environ["LEAN_BIN"],
                            "--out",str(out)],cwd=ROOT,check=True,capture_output=True)
            d=json.loads((out/"run.json").read_text())
            rect=d["results"]["rectangleWork"]
            self.assertFalse(rect["baseline"])
            self.assertTrue(rect["retrieval"]["accepted"])
            self.assertFalse(rect["unrelated_control"]["accepted"])
            self.assertEqual(rect["diagnostic"]["sufficient_subset"],["List.sum_replicate_nat"])
            self.assertFalse(d["results"]["delayedWork"]["retrieval"]["accepted"])
            self.assertTrue(all(len(t[a]["attempts"])<=3 for t in d["results"].values()
                                for a in ("retrieval","unrelated_control")))
            self.assertEqual(r.core.digest((out/"Certificates.lean").read_bytes()),
                             d["certificate"]["sha256"])

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from discovery import diagnose_probes as d

ROOT = Path(__file__).resolve().parents[1]


class ProbeDiagnosisTests(unittest.TestCase):
    def test_signature_collisions_and_identifiability(self):
        self.assertEqual(d.report_geometry(d.BASE)["vectors"],[[1,1,1],[1,1,1]])
        self.assertEqual(d.report_geometry(d.BASE)["signatures"],21)
        for probes in (d.BASIS,d.PACKED):
            self.assertEqual(d.report_geometry(probes)["signatures"],325)
            self.assertEqual(d.report_geometry(probes)["largest_bucket"],1)

    def test_budget_matched_control(self):
        probes=d.choose_equal_step_pair()
        self.assertEqual(len(probes),2)
        self.assertEqual(sum(map(len,probes)),sum(map(len,d.BASE)))
        self.assertLess(d.report_geometry(probes)["signatures"],325)

    @unittest.skipUnless(os.environ.get("LEAN_BIN"), "set LEAN_BIN to exercise Lean")
    def test_frozen_panel_and_formal_certificates(self):
        with tempfile.TemporaryDirectory() as tmp:
            out=Path(tmp)/"run"
            subprocess.run([sys.executable,"-m","discovery.diagnose_probes","--lean",
                            os.environ["LEAN_BIN"],"--out",str(out)],cwd=ROOT,
                           check=True,capture_output=True)
            result=json.loads((out/"run.json").read_text())
            self.assertFalse(result["training_performed"])
            self.assertEqual({x["proved"] for x in result["results"]["original"]["archived"].values()},{13})
            self.assertEqual({x["proved"] for x in result["results"]["packed"]["archived"].values()},{18})
            self.assertEqual({x["proved"] for x in result["results"]["basis"]["fresh"].values()},{6})
            ref=result["certificate"]
            self.assertEqual(d.r.digest((out/ref["file"]).read_bytes()),ref["sha256"])

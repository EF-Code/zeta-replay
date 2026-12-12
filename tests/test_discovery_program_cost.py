import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from discovery import program_cost as cost

ROOT=Path(__file__).resolve().parents[1]


class ProgramCostTests(unittest.TestCase):
    def test_original_proposer_is_pinned(self):
        self.assertEqual(cost.core.digest(Path(cost.revise.__file__).read_bytes()),cost.FROZEN)

    def test_newton_interpolation_fails_on_square_sum_extrapolation(self):
        coefficients=cost.revise.differences([0,0,1])
        self.assertEqual(cost.predictions(coefficients,3),3)
        self.assertEqual(cost.expr(coefficients),"(costPairs n)")

    @unittest.skipUnless(os.environ.get("LEAN_BIN"),"set LEAN_BIN to exercise Lean")
    def test_lean_cross_domain_statuses_and_adjudication_cap(self):
        with tempfile.TemporaryDirectory() as t:
            out=Path(t)/"run"
            subprocess.run([sys.executable,"-m","discovery.program_cost","--lean",os.environ["LEAN_BIN"],
                            "--out",str(out)],cwd=ROOT,check=True,capture_output=True)
            report=json.loads((out/"run.json").read_text())
            rows=report["outcomes"]
            self.assertEqual({k for k,v in rows.items() if v["status"]=="proved"},
                             {"constantWork","oddWork","strideWork"})
            self.assertTrue(all(len(v["steps"])<=2 for v in rows.values()))
            self.assertEqual(rows["squareWork"]["status"],"refuted_in_synthesis")
            self.assertEqual(rows["rectangleWork"]["status"],"unproved_by_uniform_template")
            self.assertIn("Independent proof succeeds",rows["rectangleWork"]["diagnostic"])
            self.assertEqual(rows["delayedWork"]["later_mismatches"][0]["n"],8)
            self.assertEqual(cost.core.digest((out/"Certificates.lean").read_bytes()),
                             report["certificate"]["sha256"])

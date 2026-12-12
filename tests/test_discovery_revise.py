import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from discovery import revise as r

ROOT=Path(__file__).resolve().parents[1]


class RevisionTests(unittest.TestCase):
    def test_solver_fails_closed_on_bad_basis(self):
        with self.assertRaisesRegex(ValueError,"rank-deficient"):
            r.solve([[1,1],[1,1]],[1,1])
        with self.assertRaisesRegex(ValueError,"natural-coefficient"):
            r.solve([[2]],[1])

    def test_counterexample_drives_interpolation(self):
        observed=[r.observe(0),r.observe(1)]
        first=r.symbolic(observed)
        witness=r.counterexample(first,(2,3))
        self.assertEqual(witness,{"copies":2,"word":"DR","observed":1,"predicted":0})
        revised=r.symbolic([*observed,r.observe(witness["copies"])])
        self.assertEqual(r.at(revised,3).coeffs,r.observe(3)["coefficients"])
        self.assertEqual(r.differences([0,0,1]),(0,0,1))

    @unittest.skipUnless(os.environ.get("LEAN_BIN"),"set LEAN_BIN to exercise Lean")
    def test_universal_certificate_and_matched_budget(self):
        with tempfile.TemporaryDirectory() as t:
            out=Path(t)/"run"
            subprocess.run([sys.executable,"-m","discovery.revise","--lean",os.environ["LEAN_BIN"],
                            "--out",str(out)],cwd=ROOT,check=True,capture_output=True)
            report=json.loads((out/"run.json").read_text())
            self.assertEqual(report["guidance"]["adjudication_queries"],2)
            self.assertEqual(report["widened_fixed"]["adjudication_queries"],2)
            self.assertTrue(all(not c["fixed_baseline_has_certificate"] for c in report["fresh_checks"]))
            self.assertEqual(r.core.digest((out/"Certificates.lean").read_bytes()),
                             report["certificate"]["sha256"])

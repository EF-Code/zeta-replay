import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from discovery import period_escalation as e

ROOT=Path(__file__).resolve().parents[1]


class PeriodEscalationTests(unittest.TestCase):
    def test_stride_witnesses_exclude_candidate_periods(self):
        f=lambda n:n*n+n//7
        self.assertTrue(all(e.stride_witness(f,m) for m in (3,4,5,6)))
        self.assertIsNone(e.stride_witness(f,7))
        self.assertTrue(all(e.stride_witness(lambda n:n**3,m) for m in range(1,9)))

    def test_stride_filter_does_not_read_other_residues_after_failure(self):
        samples=[]
        def f(n):
            samples.append(n)
            return n**3
        result=e.stride_witness(f,8)
        self.assertEqual(samples,[0,8,16,24])
        self.assertNotEqual(result["lhs"],result["rhs"])

    @unittest.skipUnless(os.environ.get("LEAN_BIN"),"set LEAN_BIN to exercise Lean")
    def test_extended_lean_proofs_and_correct_abstention(self):
        with tempfile.TemporaryDirectory() as temp:
            out=Path(temp)/"run"
            subprocess.run([sys.executable,"-m","discovery.period_escalation","--lean",
                            os.environ["LEAN_BIN"],"--out",str(out)],cwd=ROOT,
                           check=True,capture_output=True)
            data=json.loads((out/"run.json").read_text())
            for arm in data["arms"].values():
                rs=arm["cases"]
                self.assertEqual(arm["proved"],6)
                self.assertEqual(rs["seventhFee"]["period"],7)
                self.assertEqual(rs["braidedMeter"]["period"],6)
                self.assertEqual(rs["eighthMeter"]["period"],8)
                self.assertEqual(rs["cubicMeter"]["result"],"no_supported_period")
                self.assertEqual(rs["lateMeter"]["result"],"unproved")
                self.assertIsNone(rs["lateMeter"]["expansion"])
            self.assertLess(data["arms"]["stride_first"]["observations"],
                            data["arms"]["prefetch_first"]["observations"])
            self.assertEqual(e.core.digest((out/"Certificates.lean").read_bytes()),
                             data["certificate"]["sha256"])

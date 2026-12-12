import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from discovery import parity_switch as p

ROOT=Path(__file__).resolve().parents[1]


class ParitySwitchTests(unittest.TestCase):
    def test_fit_and_identical_branch_simplification(self):
        sample=p.Reads(tuple(n//2 for n in range(8)))
        fit=p.fit(sample)
        self.assertEqual(fit,((0,1,0),(0,1,0)))
        self.assertEqual(p.parity_expr(fit),"(n / 2)")
        self.assertEqual(set(sample.used),set(range(6)))

    @unittest.skipUnless(os.environ.get("LEAN_BIN"),"set LEAN_BIN to exercise Lean")
    def test_matched_budget_parity_and_period_three(self):
        with tempfile.TemporaryDirectory() as t:
            out=Path(t)/"run"
            subprocess.run([sys.executable,"-m","discovery.parity_switch","--lean",os.environ["LEAN_BIN"],
                            "--out",str(out)],cwd=ROOT,check=True,capture_output=True)
            d=json.loads((out/"run.json").read_text())
            self.assertEqual({arm["proved"] for arm in d["arms"].values()},{4})
            self.assertEqual(d["arms"]["switch"]["tasks"]["plainCharge"]["grammar"],"plain")
            self.assertEqual(d["arms"]["wide"]["tasks"]["plainCharge"]["grammar"],"parity")
            for arm in d["arms"].values():
                self.assertFalse(arm["tasks"]["thirdFee"]["proved"])
                self.assertTrue(all(len(row["checks"])<=2 and len(row["observations"])<=8
                                    for row in arm["tasks"].values()))
            self.assertEqual(p.core.digest((out/"Certificates.lean").read_bytes()),
                             d["certificate"]["sha256"])

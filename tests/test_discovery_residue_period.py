import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from discovery import residue_period as r

ROOT=Path(__file__).resolve().parents[1]


class ResiduePeriodTests(unittest.TestCase):
    def test_fit_uses_numeric_observations_and_simplifies_equal_branches(self):
        seen=r.parity.Reads(tuple(n//3 for n in r.WINDOW))
        model=r.fit(seen,3)
        self.assertEqual(model,((0,1,0),)*3)
        self.assertEqual(r.source_expr(model),"(n / 3)")
        self.assertEqual(set(seen.used),set(range(9)))

    @unittest.skipUnless(os.environ.get("LEAN_BIN"),"set LEAN_BIN to exercise Lean")
    def test_finds_three_and_four_and_abstains_outside_range(self):
        with tempfile.TemporaryDirectory() as t:
            out=Path(t)/"run"
            subprocess.run([sys.executable,"-m","discovery.residue_period","--lean",
                            os.environ["LEAN_BIN"],"--out",str(out)],cwd=ROOT,
                           check=True,capture_output=True)
            d=json.loads((out/"run.json").read_text())
            for key,arm in d["arms"].items():
                self.assertEqual(arm["proved"],5)
                self.assertEqual({k:row["period"] for k,row in arm["tasks"].items()},
                                 {"plainCharge":1,"oddCount":2,"thirdFee":3,"tripleScan":3,
                                  "quarterFee":4,"seventhFee":None})
                self.assertEqual(arm["tasks"]["seventhFee"]["result"],"no_supported_period")
            self.assertLess(d["arms"]["incremental"]["observations"],d["arms"]["wide"]["observations"])
            self.assertEqual(r.core.digest((out/"Certificates.lean").read_bytes()),
                             d["certificate"]["sha256"])

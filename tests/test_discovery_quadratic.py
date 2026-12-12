import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from discovery import quadratic as q

ROOT = Path(__file__).resolve().parents[1]


class QuadraticTests(unittest.TestCase):
    def test_geometry_and_bounded_grammar(self):
        preds=q.grammar()
        self.assertEqual(len(preds),972)
        signatures=[q.geometry(preds,words)["distinct_signatures"] for words in q.PANELS.values()]
        self.assertEqual(signatures,[48,324,972])
        full=q.PANELS["order_aware_basis"]
        self.assertEqual(q.compatible(preds,"qTriple",full),[])
        self.assertEqual(len(q.compatible(preds,"qRepeat",full)),1)

    def test_order_is_only_seen_by_an_order_sensitive_probe(self):
        self.assertEqual(q.coordinates("DR")[1:],q.coordinates("RD")[1:])
        self.assertNotEqual(q.coordinates("DR")[0],q.coordinates("RD")[0])

    def test_adaptive_observations_keep_the_true_formula(self):
        for name in ("qRepeat","qMirror","qSwapHead","qSwapTail"):
            full=q.compatible(q.grammar(),name,q.PANELS["order_aware_basis"])
            active,steps,_=q.adaptive(q.grammar(),name)
            self.assertLessEqual(len(steps),7)
            self.assertTrue(set(full).issubset(active))

    @unittest.skipUnless(os.environ.get("LEAN_BIN"),"set LEAN_BIN to exercise Lean")
    def test_end_to_end_certification(self):
        with tempfile.TemporaryDirectory() as t:
            out=Path(t)/"run"
            subprocess.run([sys.executable,"-m","discovery.quadratic","--lean",os.environ["LEAN_BIN"],
                            "--out",str(out)],cwd=ROOT,check=True,capture_output=True)
            x=json.loads((out/"run.json").read_bytes())
            targets=x["result"]["order_aware_basis"]["targets"]
            self.assertEqual(sum(v["status"]=="proved" for v in targets.values()),4)
            self.assertEqual(targets["qTriple"]["status"],"no_compatible_formula")
            self.assertEqual(q.core.digest((out/"Certificates.lean").read_bytes()),
                             x["certificate"]["sha256"])

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from discovery import scale
from discovery import recursive as r

ROOT = Path(__file__).resolve().parents[1]


class ScalingTests(unittest.TestCase):
    def test_expanded_pool_and_neutral_warm_start(self):
        family = r.Family(*scale.TRAIN[0])
        self.assertEqual(sum(len(scale.slate(family,f)) for f in r.FIELDS),349)
        initial = json.loads(scale.PARENT.read_bytes())["weights"]
        extended = initial + [0]*(scale.WIDE-len(initial))
        slate = scale.rank(family,initial,scale.TRAIN_TOP)
        self.assertEqual(slate,scale.rank(family,extended,scale.TRAIN_TOP))
        self.assertEqual(len(scale.features(slate[0],True)),171)
        self.assertEqual(len(slate),12)

    def test_smaller_checkpoint_wins_ties_and_no_regression_is_required(self):
        panels={"incumbent":{"a":1,"b":1},"matched-11":{"a":2,"b":1},"wide-171":{"a":1,"b":2}}
        self.assertEqual(scale.winner(panels)[0],"matched-11")
        panels["wide-171"]={"a":3,"b":0}
        self.assertFalse(scale.winner(panels)[1]["wide-171"]["passed"])

    @unittest.skipUnless(os.environ.get("LEAN_BIN"), "set LEAN_BIN to exercise Lean")
    def test_scale_run_rechecks_and_matches_the_budget(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)/"run"
            subprocess.run([sys.executable,"-m","discovery.scale","--out",str(out),
                            "--lean",os.environ["LEAN_BIN"]],cwd=ROOT,check=True,capture_output=True)
            result=json.loads((out/"run.json").read_bytes())
            self.assertEqual(len(result["discovery"]),72)
            train=json.loads((out/"training.json").read_bytes())
            holdout={r.Family(*f).name for f in scale.HOLDOUT}
            self.assertFalse(any(c["family"] in holdout or c["status"] not in {"proved","refuted"} for c in train))
            self.assertEqual({arm["query_count"] for arm in result["arms"].values()},{18})
            self.assertGreater(result["arms"]["wide-171"]["changed_weights"],11)
            for arm in result["arms"].values():
                obj=arm["checkpoint"]
                self.assertEqual(r.digest((out/obj["file"]).read_bytes()),obj["sha256"])
            self.assertEqual(result["active"],result["arms"][result["selected"]]["checkpoint"])

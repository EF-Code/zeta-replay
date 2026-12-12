import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from discovery import weight_holdout as w

ROOT=Path(__file__).resolve().parents[1]


class HarderHoldoutTests(unittest.TestCase):
    def test_shape_split_and_distinct_laws(self):
        train,test=w.sample_protocol()
        self.assertEqual((len(train),len(test)),(24,60))
        self.assertEqual(len({w.full_signature(f) for f in [*train,*test]}),84)
        self.assertFalse({w.group(f) for f in train}&{w.group(f) for f in test})
        self.assertEqual(w.sample_protocol(),(train,test))

    def test_rank_cannot_jump_over_a_failed_probe(self):
        family=w.sample_protocol()[1][0]
        groups=w.slabs(family)
        self.assertEqual(sum(map(len,groups)),1274)
        self.assertIn(w.select(groups,[0.5]*w.scale.WIDE,1)[0],groups[0])

    @unittest.skipUnless(os.environ.get("LEAN_BIN"),"set LEAN_BIN to exercise Lean")
    def test_paired_lean_outcomes_and_provenance(self):
        with tempfile.TemporaryDirectory() as temp:
            out=Path(temp)/"run"
            subprocess.run([sys.executable,"-m","discovery.weight_holdout","--lean",os.environ["LEAN_BIN"],
                            "--out",str(out)],cwd=ROOT,check=True,capture_output=True)
            data=json.loads((out/"run.json").read_text())
            self.assertEqual(sum(data["paired"].values()),60)
            self.assertTrue(all(len(r)==60 for r in data["queries"].values()))
            self.assertEqual(data["candidate_proved"]-data["incumbent_proved"],
                             data["paired"]["updated_only"]-data["paired"]["incumbent_only"])
            self.assertGreater(data["changed_weights"],11)
            training=json.loads((out/"training.json").read_text())
            self.assertFalse({r["family"] for r in training}&
                             {r["family"] for r in data["queries"]["incumbent"]})
            for key in ("certificate","manifest","training","incumbent","candidate"):
                obj=data[key]
                self.assertEqual(w.r.digest((out/obj["file"]).read_bytes()),obj["sha256"])

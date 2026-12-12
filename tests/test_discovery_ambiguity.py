import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from discovery import ambiguity as q

ROOT=Path(__file__).resolve().parents[1]


class AmbiguityTests(unittest.TestCase):
    def test_extra_target_call_only_when_needed(self):
        _,old,_=q.get_archived()
        hist={}
        for family in old:
            bucket=q.h.slabs(family)[0]
            hist.setdefault(len(bucket)>1,(family,bucket))
        self.assertEqual(set(hist),{False,True})
        for ambiguous,(f,bucket) in hist.items():
            calls=[]
            def record(family,word):
                calls.append(word)
                return q.observe(family,word)
            guess,_,_=q.guard(f,bucket,probe=record)
            self.assertEqual(calls,[""] if ambiguous else [])
            self.assertEqual(guess,q.packed(f))

    def test_fresh_response_signatures_are_disjoint(self):
        _,old,_=q.get_archived()
        fresh=q.fresh_set()
        self.assertEqual(len(fresh),24)
        self.assertFalse({q.h.full_signature(f) for f in old}&
                         {q.h.full_signature(f) for f in fresh})

    @unittest.skipUnless(os.environ.get("LEAN_BIN"),"set LEAN_BIN to exercise Lean")
    def test_actual_lean_verdicts_and_probe_counts(self):
        with tempfile.TemporaryDirectory() as t:
            out=Path(t)/"run"
            subprocess.run([sys.executable,"-m","discovery.ambiguity","--lean",os.environ["LEAN_BIN"],
                            "--out",str(out)],cwd=ROOT,check=True,capture_output=True)
            r=json.loads((out/"run.json").read_text())
            self.assertEqual(r["groups"]["archived"]["proved"],{"guarded":60,"incumbent":37,"updated":45})
            self.assertEqual(r["groups"]["fresh"]["proved"]["guarded"],24)
            for group in r["groups"].values():
                self.assertEqual(group["guarded_probe_count"],2*group["cases"]+group["extra_probes"])
                self.assertEqual(group["saved_vs_always"],group["cases"]-group["extra_probes"])
            self.assertEqual(q.r.digest((out/"Certificates.lean").read_bytes()),
                             r["certificate"]["sha256"])

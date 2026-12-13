import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from discovery import erdos_bench as b
from discovery import erdos_reference as ref

ROOT=Path(__file__).resolve().parents[1]


class ErdosBenchTests(unittest.TestCase):
    def test_manifest_has_fixed_budgets_and_no_reference_hints(self):
        self.assertEqual(len(b.SLATE),8)
        self.assertEqual(len({r["id"] for r in b.TASKS}),10)
        self.assertEqual(sum(x["tier"]=="negative_control" for x in b.TASKS),1)
        self.assertNotIn("ref_",b.CONTEXT)
        self.assertNotIn("ReferenceBody",Path(b.__file__).read_text())

    def test_acceptance_gate_rejects_untrusted_axioms(self):
        self.assertTrue(b.accept_output("'candidate' depends on axioms: [propext]","candidate"))
        self.assertFalse(b.accept_output("'candidate' depends on axioms: [sorryAx]","candidate"))
        self.assertFalse(b.accept_output("warning: declaration uses sorry","candidate"))

    @unittest.skipUnless(os.environ.get("LEAN_BIN"),"set LEAN_BIN to exercise Lean")
    def test_reference_proves_or_refutes_exact_targets(self):
        body,names=ref.manifest()
        self.assertEqual(len(names),10)
        self.assertTrue(b.check(os.environ["LEAN_BIN"],body,names,30)[0])

    @unittest.skipUnless(os.environ.get("LEAN_BIN"),"set LEAN_BIN to exercise Lean")
    def test_bounded_baseline_no_false_accept_and_clean_prompts(self):
        with tempfile.TemporaryDirectory() as tmp:
            out=Path(tmp)/"run"
            subprocess.run([sys.executable,"-m","discovery.erdos_bench","--lean",os.environ["LEAN_BIN"],
                            "--out",str(out)],cwd=ROOT,check=True,capture_output=True)
            data=json.loads((out/"run.json").read_text())
            bundle=json.loads((out/"prompts.json").read_text())
            self.assertEqual(data["by_tier"]["negative_control"]["proved"],0)
            self.assertEqual(data["by_tier"]["finite"]["proved"],2)
            self.assertTrue(all(len(row["attempts"])<=8 for row in data["cases"]))
            self.assertEqual(set(bundle),{"cases","context"})
            self.assertTrue(all(set(row)=={"id","statement"} for row in bundle["cases"]))

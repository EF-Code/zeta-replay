import unittest, json, gzip, re, tempfile
from pathlib import Path
from discovery import neural_textbook as nt, stateful_textbook as sc

class NeuralTextbookTests(unittest.TestCase):
    def test_state_serialization(self):
        self.assertEqual(nt.strings({"context":["n : Nat","h : n >\n  2"],"goal":"n >\n  1"}),("<VAR>n : Nat<VAR>h : n > 2","<GOAL>n > 1"))
    def test_empty_context(self):
        self.assertEqual(nt.strings({"context":[],"goal":"True"}),("","<GOAL>True"))
    def test_wrong_weights_rejected(self):
        with tempfile.TemporaryDirectory() as tmp:
            p=Path(tmp);(p/"model.safetensors").write_bytes(b"wrong")
            with self.assertRaises(ValueError):nt.verify_model(p)
    def test_frozen_source_excludes_prior_cohorts(self):
        proofnet=sc.ROOT.parent/"external/ProofNet-Verified"
        if not proofnet.exists():self.skipTest("requires pinned external checkout")
        fresh=nt.frozen(proofnet)
        self.assertEqual(len(fresh),18)
        self.assertEqual(len({r["case"] for r in fresh}),18)
        self.assertEqual(len({re.sub(r"\s+","",r["statement"]) for r in fresh}),18)
        old=json.loads((sc.ROOT/"experiments/textbook-transfer/cohort.json").read_text())
        for folder in ("textbook-stateful","typed-textbook"):
            old+=json.loads(gzip.decompress((sc.ROOT/"experiments"/folder/"cohort.json.gz").read_bytes()))
        self.assertFalse({r["case"] for r in old}&{r["case"] for r in fresh})

if __name__=="__main__":unittest.main()

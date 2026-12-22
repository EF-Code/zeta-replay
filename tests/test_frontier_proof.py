import gzip,json,re,unittest
from discovery import frontier_proof as fp,stateful_textbook as sc
class FrontierProofTests(unittest.TestCase):
    def setUp(self):self.row={"statement":"(n : Nat) : n + 0 = n","prelude":"import Lean"}
    def block(self,proof,stmt=None):return "```lean4\n"+"theorem zr_textbook_test "+(stmt or self.row["statement"])+" := by\n  "+proof+"\n```"
    def test_exact_statement_and_multiline(self):
        self.assertEqual(fp.extract(self.block("have h : n + 0 = n := by\n    rfl\n  exact h"),self.row),"have h : n + 0 = n := by\n  rfl\nexact h")
    def test_ignore_admitted_draft(self):
        self.assertEqual(fp.extract(self.block("sorry")+"\n"+self.block("rfl"),self.row),"rfl")
    def test_modified_or_truncated_rejected(self):
        self.assertIsNone(fp.extract(self.block("rfl","(n : Nat) : n = n"),self.row))
        self.assertIsNone(fp.extract(self.block("rfl")[:-3],self.row))
    def test_commands_rejected(self):
        for p in ("sorry","exact by run_tac pure ()","rfl\naxiom bad : False","native_decide","rfl\n#eval 1"):
            self.assertIsNone(fp.extract(self.block(p),self.row))
    def test_frozen_disjoint(self):
        root=sc.ROOT.parent/"external/ProofNet-Verified"
        if not root.exists():self.skipTest("pinned external checkout missing")
        rows=fp.frozen(root);self.assertEqual(len(rows),6)
        old=json.loads((sc.ROOT/"experiments/textbook-transfer/cohort.json").read_text())
        for folder in ("textbook-stateful","typed-textbook","neural-textbook","learned-policy"):
            old+=json.loads(gzip.decompress((sc.ROOT/"experiments"/folder/"cohort.json.gz").read_bytes()))
        self.assertFalse({r["case"] for r in rows}&{r["case"] for r in old})
if __name__=="__main__":unittest.main()

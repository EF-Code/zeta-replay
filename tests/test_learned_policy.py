import gzip,json,re,unittest
from discovery import learned_policy as lp, stateful_textbook as sc

class LearnedPolicyTests(unittest.TestCase):
    def test_model_markers(self):
        self.assertEqual(lp.admissible("exact <a>Nat.add_zero</a> n"),"exact Nat.add_zero n")
    def test_restrict_candidates(self):
        for x in ("sorry","exact by sorry","exact (by run_tac pure ())","simp; sorry","exact Lean.foo","import Mathlib","exact foo\naxiom bad : False","run_tac foo","#eval 1"):
            self.assertIsNone(lp.admissible(x),x)
        for x in ("rfl","apply Nat.add_comm","rw [← add_zero]","exact ⟨h, h⟩","rcases h with ⟨a, b⟩","exact?"):
            self.assertEqual(lp.admissible(x),x)
    def test_prompt_packs_rank_nearest_goal(self):
        g=[{"pretty":"n : Nat\n⊢ n = n"}]
        states={x:{"name":x,"context":["n : Nat"],"goal":"n = n"} for x in ("A","B")}
        prompt,used=lp.prompt(g,["A","B"],states,512)
        self.assertEqual(used,["A","B"])
        self.assertLess(prompt.index("<a>B</a>"),prompt.index("<a>A</a>"))
        self.assertTrue(prompt.endswith(g[0]["pretty"]))
        self.assertEqual(lp.prompt(g,[],states,3),(None,[]))
    def test_frozen_cohort_disjoint(self):
        root=sc.ROOT.parent/"external/ProofNet-Verified"
        if not root.exists():self.skipTest("external checkout unavailable")
        rows=lp.frozen(root)
        self.assertEqual(len(rows),12)
        old=json.loads((sc.ROOT/"experiments/textbook-transfer/cohort.json").read_text())
        for folder in ("textbook-stateful","typed-textbook","neural-textbook"):
            old+=json.loads(gzip.decompress((sc.ROOT/"experiments"/folder/"cohort.json.gz").read_bytes()))
        self.assertFalse({r["case"] for r in old}&{r["case"] for r in rows})
        self.assertEqual(len({re.sub(r"\s+","",r["statement"]) for r in rows}),12)
if __name__=="__main__":unittest.main()

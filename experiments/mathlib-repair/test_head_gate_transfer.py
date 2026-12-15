import unittest
from pathlib import Path

from build_head_probe import attach_gate
from head_gate_transfer import metrics, names
from rewrite_prefix_ablation import fragments


class HeadGateTests(unittest.TestCase):
    def test_gate_experiment_does_not_replace_production_entrypoint(self):
        raw=(Path(__file__).resolve().parents[2]/"lean/PremiseRank.lean").read_text()
        result=attach_gate(raw)
        self.assertIn('elab "zr_portfolio"',result)
        self.assertIn('headGate : Bool := false',result)
        self.assertIn("(!headGate || sameHead)",result)
        self.assertIn('elab "zr_head_relation"',result)

    def test_parse_rank_result_rejects_duplicates(self):
        self.assertEqual(names({"infos":['zr-head-json ["Finset.foo","Finset.bar"]']}),
                         ["Finset.foo","Finset.bar"])
        with self.assertRaises(ValueError):
            names({"infos":['zr-head-json ["Finset.foo","Finset.foo"]']})

    def test_policy_does_not_substitute_oracle_for_top_choice(self):
        row=dict(id="x",arms=dict(scope=["a","b"],relation=[]),
                 trials={"direct":{"application":"unchanged","closed":False},
                         "a":{"application":"rejected","closed":False},
                         "b":{"application":"progressed","closed":True}})
        s=metrics([row])
        self.assertEqual(s["scope"]["top1_closed"],0)
        self.assertEqual(s["scope"]["first_checked_closed"],1)
        self.assertEqual(s["relation"]["goals_with_candidates"],0)

    def test_rewrite_list_never_splits_nested_commas(self):
        self.assertEqual(fragments("rw [← lemma (a, b), foo (f ⟨x, y⟩), bar]"),
                         ["← lemma (a, b)","foo (f ⟨x, y⟩)","bar"])
        self.assertEqual(fragments("rw [h] at h2"),[])
        with self.assertRaises(ValueError):
            fragments("rw [f (a, h]")


if __name__=="__main__":
    unittest.main()

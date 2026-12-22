import unittest
from discovery.mechanism_library import binders,defs,macro_pool,additive_ops,proof_src,audited
from discovery.mechanism_compose import freeze,expr,compile_macro,power_depth,vals,sums

class MechanismLibraryTests(unittest.TestCase):
    def test_typed_slots(self):
        self.assertEqual(binders("(xs ys : List ZrToken) (n : Nat) : True"),[("xs","List ZrToken"),("ys","List ZrToken"),("n","Nat")])
        self.assertEqual(defs("def hello : Nat := 0\ndef other := 1"),["hello","other"])
    def test_macro_policy(self):
        learned={"counts":{"induct_cases":5,"induct":3,"simplify":1},"core_lemmas":["Nat.add_mul"],"additive_schema":[{"name":"source"}]}
        a=macro_pool("(xs : List ZrToken) : True",["zrFee"],learned)
        b=macro_pool("(xs : List ZrToken) : True",["zrFee"],learned,True)
        self.assertIn("cases x",a[0]); self.assertNotEqual(a[0],b[0])
        self.assertEqual(additive_ops("def zrFee : List ZrToken → Nat\n  | [] => 0","(xs : List ZrToken) : zrFee xs = 0",learned),[("zrFee","ZrToken")])
    def test_axiom_audit(self):
        self.assertTrue(audited({"state":"compiled","output":"'zr_target' depends on axioms: [propext, Quot.sound]"},"zr_target"))
        self.assertFalse(audited({"state":"compiled","output":"'zr_target' depends on axioms: [sorryAx]"},"zr_target"))
        self.assertFalse(audited({"state":"compiled","output":""},"zr_target"))
    def test_frozen_composition(self):
        cases=freeze()
        self.assertTrue(any(len(c["bases"])==5 and not c["present"] for c in cases))
        self.assertEqual(cases,freeze())
        for c in cases:
            self.assertEqual(c["present"],c["target"] in sums([vals(b,k) for b,k in zip(c["bases"],c["depths"])]))
            for b,k in zip(c["bases"],c["depths"]):
                self.assertEqual(k,power_depth(b,c["target"]))
        c=next(c for c in cases if len(c["bases"])==5 and not c["present"])
        op={"split_rewrite":"zrSums, List.mem_flatMap, List.mem_map","witness_pattern":"⟨x, hx, y, hy, he⟩","leaf_operator":"zrTruncate"}
        body=compile_macro(c,op)
        self.assertEqual(body.count("exact zrTruncate"),5)
        self.assertEqual(body.count("obtain ⟨x, hx, hmap⟩"),4)
        self.assertLess(compile_macro(c,op,True).count("exact zrTruncate"),5)
if __name__=="__main__":unittest.main()

import unittest
from discovery.typed_textbook import rerank,plans

class TypedRetrievalTests(unittest.TestCase):
    def test_closed_proof_prioritized(self):
        pool=["A","B","C"]
        root={"rows":[{"goal":0,"probe":{"name":"A","mode":"apply","applicable":True,"progress":True,"remaining":2,"residual_size":40,"overlap":0}},
                      {"goal":0,"probe":{"name":"B","mode":"apply","applicable":True,"progress":True,"remaining":0,"residual_size":0,"overlap":0}}]}
        ranked,_=rerank(pool,root,{})
        self.assertEqual(ranked,["B","A","C"])
    def test_no_viable_preserves_coarse(self):
        self.assertEqual(rerank(["B","A"],{},{}),(["B","A"],{}))
    def test_same_plan_shape_equal_width(self):
        p,q=plans(["Nat.add_comm","Nat.add_assoc"]),plans(["Nat.mul_comm","Nat.mul_assoc"])
        self.assertEqual([len(x) for x in p],[len(x) for x in q])
        with self.assertRaises(ValueError):plans(["Nat.add_comm; sorry"])
    def test_branch_closer_prioritized(self):
        pool=["A","B"]
        split={"rows":[{"goal":1,"probe":{"name":"B","mode":"apply","applicable":True,"remaining":0}}]}
        ranked,branches=rerank(pool,{},split)
        self.assertEqual(ranked,["B","A"])
        self.assertEqual(branches,{"1":["B"]})
if __name__=="__main__":unittest.main()

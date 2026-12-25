import unittest,json
from pathlib import Path
from collections import Counter
from rl_env.direct_weight_policy import schedule,menu_order,ARMS
class TestDirectWeightPolicy(unittest.TestCase):
    def test_schedule(self):
        t={"episodes":[{} for _ in range(20)]}
        a=schedule(t);self.assertEqual(a,schedule(t));self.assertEqual(len(a),40)
        self.assertEqual(Counter(a),Counter({i:2 for i in range(20)}))
        self.assertEqual(len(set(a[:20])),20);self.assertEqual(len(set(a[20:])),20)
        for i in range(40):
            for j in range(9):self.assertEqual(sorted(menu_order(i,j)),list(range(4)))
    def test_arms(self):self.assertEqual(ARMS,(("matched_lora",5e-5),("direct_5e-6",5e-6),("direct_5e-5",5e-5)))

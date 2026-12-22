import unittest
from discovery import blueprint_gate as bg
class BlueprintTests(unittest.TestCase):
    def test_topological(self):
        nodes=[{"name":"zr_b","parents":["zr_a"]},{"name":"zr_a","parents":[]}]
        self.assertEqual([n["name"] for n in bg.order(nodes)],["zr_a","zr_b"])
    def test_cycle(self):
        with self.assertRaises(ValueError):bg.order([{"name":"zr_a","parents":["zr_b"]},{"name":"zr_b","parents":["zr_a"]}])
    def test_unknown_or_duplicate(self):
        with self.assertRaises(ValueError):bg.order([{"name":"zr_a","parents":["zr_missing"]}])
        with self.assertRaises(ValueError):bg.order([{"name":"zr_a","parents":[]},{"name":"zr_a","parents":[]}])
    def test_no_admissions(self):
        with self.assertRaises(ValueError):bg.declaration({"name":"zr_a","statement":": False","proof":"sorry"})
if __name__=="__main__":unittest.main()

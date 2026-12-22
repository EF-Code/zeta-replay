import unittest
from discovery.stateful_textbook import key,plans_for,encode_plan,audit,engine_src

class StatefulProofTests(unittest.TestCase):
    def test_exact_key(self):
        row={'statement':': True','prelude':'import Lean','sha256':'x'}
        lock={'lean':'4','env':'a'}
        k=key(row,lock)
        self.assertNotEqual(k,key(dict(row,statement=': False'),lock))
        self.assertNotEqual(k,key(dict(row,prelude='import Lean.Meta'),lock))
        self.assertNotEqual(k,key(row,dict(lock,env='b')))
    def test_prefix_and_guard(self):
        p=plans_for(['Nat.add_comm'],True);actions,encoded=encode_plan(p)
        self.assertTrue(all(x[0]==encoded[0][0] for x in encoded))
        self.assertIn('zr_forward Nat.add_comm',actions)
        with self.assertRaises(ValueError):plans_for(['foo; sorry'],True)
    def test_audit(self):
        self.assertFalse(audit({'state':'compiled','output':"'zr_textbook_test' depends on axioms: [sorryAx]"}))
        self.assertTrue(audit({'state':'compiled','output':"'zr_textbook_test' depends on axioms: [Classical.choice, propext, Quot.sound]"}))
    def test_render_exact(self):
        r={'statement':'(p : Prop) (h : p) : p','prelude':'import Lean'}
        src=engine_src(r,[['intros','assumption']],2)
        self.assertIn('theorem zr_textbook_test '+r['statement'],src)
        self.assertNotIn('axiom zr_textbook_test',src)
if __name__=='__main__':unittest.main()

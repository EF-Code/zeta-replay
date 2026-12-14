import unittest
from scoped_cardinality import pool
from structural_menu import menu


class ScopedRetrievalTests(unittest.TestCase):
    def test_priority_uses_target_not_local_context(self):
        self.assertEqual(pool("h : #s.image f = 2\n⊢ #(s.filter p) ≤ #s")[0],
                         "apply Finset.card_filter_le")
        self.assertNotIn("apply Finset.card_image_le", pool("h : #s.image f = 2\n⊢ #(s.filter p) ≤ #s"))
        self.assertEqual(pool("⊢ True"), [])

    def test_menu_does_not_choose_by_completion(self):
        r={"id":"x","state":"⊢ A","family":"family","line":42}
        prefixes = ["skip","ext","simp_all","rw [← a]","rw [← b]","rw [← c]"]
        trials = [{"id":"x","trials":[dict(prefix=p,outcome=o) for p,o in zip(
            prefixes, ("unchanged","progressed","progressed","rejected","progressed","closed"),strict=True)]}]
        picked,=menu([r],trials)
        self.assertEqual(picked["shortlist"][-1]["tactic"],"rw [← b]")


if __name__=="__main__":
    unittest.main()

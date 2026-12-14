import unittest
from mine import FILES, instrument, is_candidate, select

class MinerTests(unittest.TestCase):
    def test_candidates_only_narrow_single_line_tactics(self):
        for t in ("apply Eq.symm","rw [List.length_map]","exact ⟨x, hx⟩"):
            self.assertTrue(is_candidate(t))
        for t in ("exact by exact True.intro","run_tac pure ()","exact h\naxiom x : False",
                  "exact sorry","simp -- hello","simp [Nat.add_comm","rfl; native_decide"):
            self.assertFalse(is_candidate(t))

    def test_instrumentation_precedes_attached_attribute(self):
        source="module\n\n@[simp]\ntheorem thing (h : True) : True := by\n  have h' := h\n  exact h'\n"
        file=next(iter(FILES))
        rows=select(source,file)
        self.assertEqual(len(rows),1)
        self.assertEqual(rows[0]["line"],4)
        out,ranges=instrument(source,rows,{rows[0]["id"]: "rfl"},True)
        self.assertIn("@[simp]\ntheorem thing",out)
        self.assertLess(out.index("private theorem zrProbe"),out.index("@[simp]"))
        self.assertEqual(len(ranges),1)

if __name__=="__main__":
    unittest.main()

import unittest
from discovery import contest_gate as c, contest_modular as m


class ContestModularTests(unittest.TestCase):
    def test_exact_source_only(self):
        fixture = "theorem first (x : ℕ) : x = x := by\n  sorry\n" \
                  "theorem second (x : ℝ) : x = x := by\n  sorry\n"
        self.assertEqual([r["id"] for r in c.make(fixture)], ["first"])
        self.assertNotIn("sorry", c.make(fixture)[0]["statement"])

    def test_bounded_search_and_counterexample(self):
        example = m.parse("(x y : ℤ) : x ^ 2 + y ^ 2 ≠ 3")
        q, _ = m.find(example)
        self.assertEqual(q, 4)
        false = m.parse("(x y : ℤ) : x ^ 2 + y ^ 2 ≠ 5")
        candidate, rows = m.find(false)
        self.assertIsNone(candidate)
        self.assertEqual(len(rows), 30)
        self.assertTrue(all(r["collision"] is not None for r in rows))

    def test_relations_are_scope_limited(self):
        self.assertIsNone(m.parse("(x : ℤ) : x ^ 90000 ≠ 0"))
        self.assertIsNone(m.parse("(x : ℕ) : x ^ 2 ≠ 3"))
        self.assertIsNone(m.parse("(x : ℤ) : foo(x) ≠ 3"))
        self.assertIsNone(m.parse("(x : ℤ) : x ^ x ≠ 3"))

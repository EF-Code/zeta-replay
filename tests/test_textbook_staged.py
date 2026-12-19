import unittest

from discovery.textbook_staged import staged


class StagedTest(unittest.TestCase):
    def test_rewrite_is_the_only_added_operation(self):
        lemma = "Example.equality"
        no_rewrite = staged(lemma, rewrite=False).splitlines()
        yes_rewrite = staged(lemma).splitlines()
        self.assertEqual(no_rewrite, [line for line in yes_rewrite if "(rw [" not in line])
        self.assertEqual(4, sum("(rw [" in line for line in yes_rewrite))
        self.assertIn("← Example.equality", staged(lemma))

    def test_no_declaration_in_plain_arm(self):
        self.assertNotIn("rw [", staged(""))
        self.assertNotIn("(apply ", staged(""))

    def test_rejects_tactic_injection(self):
        with self.assertRaises(ValueError):
            staged("Bad; trivial")

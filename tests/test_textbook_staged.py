import os
from pathlib import Path
import unittest

from discovery.textbook_staged import staged
from discovery import textbook_transfer as tb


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

    @unittest.skipUnless(os.environ.get("LEAN_BIN"), "set LEAN_BIN to exercise Lean")
    def test_rewrite_recovers_hidden_intermediate_goal(self):
        row = {
            "prelude": "import Lean",
            "statement": "(xs : List Nat) (n : Nat) "
                         "(h : xs.reverse.reverse.length = n) : xs.length = n",
        }
        cases = [
            ("", False, "rejected"),
            ("Bool.not_not", True, "rejected"),
            ("List.reverse_reverse", False, "rejected"),
            ("List.reverse_reverse", True, "proved"),
        ]
        for lemma, rewrite, expected in cases:
            with self.subTest(lemma=lemma, rewrite=rewrite):
                proof = staged(lemma, rewrite=rewrite)
                result = tb.check(os.environ["LEAN_BIN"], Path.cwd(), tb.render(row, proof), True)
                self.assertEqual(result["state"], expected, result)

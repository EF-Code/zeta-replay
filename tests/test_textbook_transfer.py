import unittest

from discovery import textbook_transfer as bench


class TextbookTransferTest(unittest.TestCase):
    def test_elaboration_is_isolated_from_proof(self):
        row = {"prelude": "import Mathlib", "statement": "(x : Nat) : x = x"}
        self.assertIn("axiom zr_textbook_test", bench.render(row, None))
        proof = bench.render(row, "rfl")
        self.assertNotIn("\naxiom ", proof)
        self.assertIn("#print axioms zr_textbook_test", proof)

    def test_hint_only_adds_the_fact_in_primary_arms(self):
        hinted = bench.applications("Nat.add_comm")
        self.assertEqual(hinted.replace("have zr_given := @Nat.add_comm; ", ""),
                         bench.applications())

    def test_untrusted_hint_is_not_a_lean_program(self):
        for method in (bench.applications, bench.directed):
            with self.assertRaises(ValueError):
                method("Nat.add_comm; exact False.elim sorry")

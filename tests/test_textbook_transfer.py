import os
from pathlib import Path
import shutil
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
        for method in (bench.applications, bench.directed, bench.forward):
            with self.assertRaises(ValueError):
                method("Nat.add_comm; exact False.elim sorry")


    def test_forward_compares_the_same_decl_without_oracle_arguments(self):
        proof = bench.forward("Foo.bar")
        for index in range(4):
            self.assertIn(f"zr_forward Foo.bar as zr_fact candidate {index}", proof)
        self.assertIn("rcases zr_fact", proof)
        self.assertIn("rw [← zr_fact]", proof)

    @unittest.skipUnless(os.environ.get("ZETA_LEAN") or shutil.which("lean"), "Lean not installed")
    def test_forward_proof_is_kernel_audited(self):
        lean = os.environ.get("ZETA_LEAN") or shutil.which("lean")
        prelude = """opaque Pred : Nat → Prop := fun n => n = 0
theorem pack {n : Nat} (h : Pred n) : ∃ k, Pred k ∧ k = n := ⟨n, h, rfl⟩
theorem irrelevant : True := trivial"""
        row = {"prelude": prelude, "statement": "(n : Nat) (h : Pred n) : ∃ k, Pred k"}
        result = bench.check(lean, Path.cwd(), bench.render_forward(row, "pack"), True)
        self.assertEqual(result["state"], "proved", result)
        impossible = {**row, "statement": ": False"}
        result = bench.check(lean, Path.cwd(), bench.render_forward(impossible, "irrelevant"), True)
        self.assertEqual(result["state"], "rejected", result)

    def test_reuse_cohort_checks_hash_and_screening_state(self):
        ref = {"example": {"case": "example", "sha256": "abc"}}
        old = {"case": "example", "source_sha256": "abc",
               "baseline": "rejected", "elaboration": "elaborated"}
        self.assertEqual(bench.reuse_cohort(ref, [old])[0]["baseline"], {"state": "rejected"})
        with self.assertRaisesRegex(ValueError, "source drift"):
            bench.reuse_cohort(ref, [{**old, "source_sha256": "wrong"}])
        with self.assertRaisesRegex(ValueError, "inconsistent"):
            bench.reuse_cohort(ref, [{**old, "elaboration": "rejected"}])

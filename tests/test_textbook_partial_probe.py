import unittest

from discovery.textbook_partial_probe import simple_candidates


class PartialProbeTest(unittest.TestCase):
    def test_only_single_name_partial_application_is_retained(self):
        messages = [
            ("information", "Try this:\n  [apply] refine Nat.dvd_prime ?_\n  -- Remaining subgoals:\n  -- ⊢ Nat.Prime 2"),
            ("information", "Try this:\n  [apply] refine Nat.dvd_prime ?_\n"),
            ("information", "  [apply] refine X ?_; sorry\n"),
            ("information", "  [apply] refine Iff.symm (Eq.to_iff ?_)\n"),
            ("warning", "  [apply] refine Not.Info ?_\n"),
            ("information", "  [apply] refine Next.name ?_\n"),
        ]
        self.assertEqual(simple_candidates({"messages": messages}), ["Nat.dvd_prime", "Next.name"])
        self.assertEqual(simple_candidates({"messages": messages}, 1), ["Nat.dvd_prime"])

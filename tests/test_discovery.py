import os
import shutil
import unittest

from discovery.run import (
    BOUND, CHALLENGE_BOUND, Candidate, check, enumerate_candidates, run, screen, words,
)


class DiscoveryTests(unittest.TestCase):
    def test_fixed_grammar_is_unique_and_non_trivial(self):
        candidates = enumerate_candidates()
        self.assertEqual(len(candidates), 17)
        self.assertEqual(len({c.name for c in candidates}), 17)
        self.assertTrue(all(c.lhs != c.rhs for c in candidates))

    def test_bounded_screen_cannot_certify_a_universal_claim(self):
        c = Candidate("area_pair", "≤", "nine")
        small, checks = screen(c, list(words(0, BOUND)))
        self.assertIsNone(small)
        self.assertEqual(checks, 127)
        large, _ = screen(c, list(words(BOUND + 1, CHALLENGE_BOUND)))
        self.assertEqual(large["lhs"], 10)
        self.assertEqual(large["rhs"], 9)

    def test_flip_reassigns_pairs_not_total_capacity(self):
        c = Candidate("area_pair", "=", "capacity")
        self.assertEqual(c.evaluate("RRDD"), (True, 4, 4))
        self.assertEqual(c.evaluate("RDRD"), (True, 4, 4))
        not_invariant = Candidate("flip_area", "=", "area")
        self.assertEqual(not_invariant.evaluate("RD"), (False, 0, 1))

    @unittest.skipUnless(os.environ.get("LEAN_BIN"), "set LEAN_BIN to exercise Lean")
    def test_kernel_gate_rejects_sorry_and_replays_proofs(self):
        lean = shutil.which(os.environ["LEAN_BIN"])
        self.assertTrue(lean)
        self.assertFalse(check(lean, "", "theorem no : 1 = 0 := by sorry\n", ["no"]))
        self.assertTrue(check(lean, "", "theorem yes : 1 = 1 := by rfl\n", ["yes"]))
        cold, certs = run(lean, [])
        replay, replay_certs = run(lean, cold["screen_witnesses"])
        self.assertEqual(certs, replay_certs)
        self.assertEqual(len(cold["verified"]), 3)
        self.assertLess(replay["screen_checks"], cold["screen_checks"])
        self.assertEqual(replay["proof_attempts"], cold["proof_attempts"])


if __name__ == "__main__":
    unittest.main()

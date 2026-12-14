import unittest

from discovery.textbook_shortlist import diagnostic, fingerprint, overlapping


class ShortlistTest(unittest.TestCase):
    def test_alpha_and_whitespace_duplicate(self):
        a = {"name": "A_exercise_2", "fingerprint": fingerprint("(n : Nat) : n = n")}
        b = {"name": "B_exercise_8", "fingerprint": fingerprint("( m : Nat ) : m=m")}
        self.assertTrue(overlapping(a, b))

    def test_same_exercise_suffix_is_not_a_new_case(self):
        a = {"name": "A_exercise_2a", "fingerprint": fingerprint("True")}
        b = {"name": "A_exercise_2b", "fingerprint": fingerprint("False")}
        self.assertTrue(overlapping(a, b))

    def test_diagnostics_distinguish_applicable_from_used(self):
        msg = "zr-search expanded=2 hint_moves=1 residual_moves=1 proof_depth=2 proof_used_hint=false first_useful_rank=2 probes_useful=1 reused=1 order=[2, 1, 3] probe_raw_heartbeats=100 search_raw_heartbeats=1000"
        result = diagnostic({"state": "proved", "messages": [["information", msg]]})
        self.assertEqual(result["first_useful_rank"], 2)
        self.assertEqual(result["shortlist_order"], [2, 1, 3])
        self.assertEqual(result["reused"], 1)
        self.assertFalse(result["proof_used_hint"])

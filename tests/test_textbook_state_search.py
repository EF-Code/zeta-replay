import unittest

from discovery import textbook_state_search as study


class StateSearchTest(unittest.TestCase):
    def test_failure_phase_requires_observed_hint_transition(self):
        self.assertEqual(study.application_phase({"state": "budget"})["phase"], "unobserved")
        msg = "zr-search expanded=16 hint_moves=2 residual_moves=2"
        result = study.application_phase({"state": "rejected", "messages": [["error", msg]]})
        self.assertEqual(result["phase"], "residual_search")
        self.assertEqual(result["residual_moves"], 2)

    def test_solved_path_records_depth_and_hint_usage(self):
        msg = "zr-search expanded=3 hint_moves=2 residual_moves=2 proof_depth=2 proof_used_hint=true"
        result = study.application_phase({"state": "proved", "messages": [["information", msg]]})
        self.assertEqual(result["phase"], "solved")
        self.assertEqual(result["proof_depth"], 2)
        self.assertTrue(result["proof_used_hint"])

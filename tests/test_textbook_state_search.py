import unittest

from discovery import textbook_state_search as study, textbook_premise_probe as premise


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


    def test_premise_trace_tolerates_lean_pretty_print_wrapping(self):
        self.assertEqual(premise.ranked_names([
            ["information", "zr-retrieval top=[Foo.bar,\n Baz.quux, Foo.name']"]
        ]), ["Foo.bar", "Baz.quux", "Foo.name'"])
        self.assertEqual(premise.ranked_names([["error", "no candidates"]]), [])

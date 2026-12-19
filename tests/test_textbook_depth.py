import unittest
from discovery import textbook_depth as d


class DepthTests(unittest.TestCase):
    def test_extracts_complete_and_partial_proposals_as_names_only(self):
        stdout = {"messages": [
            ("information", "[apply] exact Foo.bar (by admit)"),
            ("information", "[apply] refine Foo.baz ?_"),
            ("information", "[apply] refine Foo.bar ?_"),
            ("error", "[apply] refine Bad.error ?_"),
            ("information", "[apply] refine Harmless; arbitrary_text"),
        ]}
        self.assertEqual(d.proposals(stdout), ["Foo.bar", "Foo.baz"])
        body = d.final_tactic(["Foo.bar"], "Foo.baz")
        self.assertIn("apply Foo.bar", body)
        self.assertIn("apply Foo.baz", body)
        self.assertNotIn("admit", body)

    def test_rejects_interpolated_tactic_payload_in_either_slot(self):
        with self.assertRaises(ValueError):
            d.branch("Foo.bar; admit")
        with self.assertRaises(ValueError):
            d.branch("Foo.bar", "Foo.baz; admit")

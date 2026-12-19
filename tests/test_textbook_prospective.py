import unittest
from unittest.mock import patch
from discovery import textbook_prospective as p


class TestProspective(unittest.TestCase):
    row = dict(case="unit", statement=": True", prelude="", src_sha256="0")

    def test_retrieval_never_accepts_exploratory_output(self):
        outcomes = [
            {"state": "rejected"},
            {"state": "audit_rejected", "messages": [
                ["information", "[apply] refine invalid; sorry ?_"],
                ["information", "[apply] refine And.intro ?_"],
                ["information", "[apply] refine Or.inl ?_"],
            ]},
            {"state": "rejected"}, {"state": "proved", "axioms": []},
        ]
        with patch.object(p.tb, "check", side_effect=outcomes) as check:
            result = p.trial("lean", ".", self.row)
        self.assertEqual(len(check.call_args_list), 4)
        self.assertEqual(result["candidates"], ["And.intro"])
        self.assertEqual(result["control"]["state"], "rejected")
        self.assertEqual(result["replay"]["state"], "proved")
        script = check.call_args_list[-1].args[2]
        self.assertIn("apply And.intro", script)
        self.assertNotIn("Or.inl", script)
        self.assertNotIn("sorry", script)
        self.assertEqual(result["replay"]["certificate_sha256"], p.tb.digest(script.encode()))

    def test_shared_win_short_circuits_both_arms(self):
        with patch.object(p.tb, "check", return_value={"state": "proved", "axioms": []}) as check:
            result = p.trial("lean", ".", self.row)
        check.assert_called_once()
        self.assertEqual(result["common"]["state"], "proved")
        self.assertIsNone(result["control"])
        self.assertIsNone(result["replay"])

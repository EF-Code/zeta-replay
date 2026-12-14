import unittest

from discovery import textbook_fallback as fallback


class TextbookFallbackTest(unittest.TestCase):
    def setUp(self):
        self.row = {"prelude": "", "statement": ": True"}

    def test_budgets_are_shared_and_second_arm_can_rescue(self):
        seen = []

        def check(script, seconds):
            seen.append((script, seconds))
            return {"state": "proved" if len(seen) == 2 else "budget"}

        result = fallback.score(self.row, "True.intro", check)
        self.assertEqual(result["winner"], "forward")
        self.assertEqual([x["arm"] for x in result["attempts"]], ["directed", "forward"])
        self.assertLessEqual(sum(s for _, s in seen), 50)
        for script, _ in seen:
            self.assertIn("maxHeartbeats 125000", script)

    def test_directed_success_skips_forward(self):
        def check(*_):
            return {"state": "proved"}

        result = fallback.score(self.row, "True.intro", check)
        self.assertEqual(result["winner"], "directed")
        self.assertEqual(len(result["attempts"]), 1)

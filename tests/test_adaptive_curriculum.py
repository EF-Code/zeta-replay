import unittest

from discovery.adaptive_curriculum import BUDGET, PRACTICE, ROUNDS, ROUTES, TRANSFER, curriculum


def dummy(accepted):
    return {(goal, route): {"accepted": accepted}
            for ladder in PRACTICE.values() for tier in ladder for goal in tier for route in ROUTES}


class AdaptiveCurriculumTests(unittest.TestCase):
    def test_failed_rollouts_ease_practice_without_changing_budget(self):
        trace, rankings = curriculum(dummy(False), 0, True)
        for family, rows in trace.items():
            self.assertEqual([r["level"] for r in rows], [1] + [0] * (ROUNDS - 1))
            self.assertTrue(all(len(set(r["routes"])) == BUDGET for r in rows))
            self.assertEqual(len(rankings[family]), BUDGET)

    def test_saturation_raises_difficulty_only_in_adaptive_arm(self):
        adaptive, _ = curriculum(dummy(True), 0, True)
        fixed, _ = curriculum(dummy(True), 0, False)
        for family in PRACTICE:
            self.assertEqual([r["level"] for r in adaptive[family]], [1] + [2] * (ROUNDS - 1))
            self.assertEqual([r["level"] for r in fixed[family]], [1, 0, 2, 1, 0, 2])

    def test_transfer_statements_not_repeated(self):
        practice = {g for ladder in PRACTICE.values() for tier in ladder for g in tier}
        self.assertFalse(practice & {g for goals in TRANSFER.values() for g in goals})

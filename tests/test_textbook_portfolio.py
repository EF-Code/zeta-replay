import unittest

from discovery import textbook_portfolio as p


class PortfolioTest(unittest.TestCase):
    def test_orders_cover_each_arm_once(self):
        self.assertEqual([p.arm_order(f"{n:02x}")[0] for n in range(3)], list(p.ARMS))
        self.assertTrue(all(set(p.arm_order(f"{n:02x}")) == set(p.ARMS) for n in range(3)))

    def test_budget_is_a_miss_and_scores_are_paired(self):
        manifest = dict(goals=[dict(case="x"), dict(case="y")])
        def result(*states):
            return dict(arms={arm: dict(state=s) for arm, s in zip(p.ARMS, states)})
        x = result("proved", "budget", "budget")
        y = result("rejected", "rejected", "proved")
        s = p.summary(manifest, dict(x=x, y=y))
        self.assertEqual(s["portfolio_vs"]["exact"], dict(gained=["y"], lost=["x"]))
        self.assertEqual(s["portfolio_vs"]["rank_one"], dict(gained=["y"], lost=[]))
        with self.assertRaisesRegex(ValueError, "incomplete"):
            p.summary(manifest, dict(x=x))

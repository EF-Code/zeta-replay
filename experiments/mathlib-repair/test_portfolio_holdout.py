import unittest

from portfolio_holdout import ARMS, build_summary, controls


class HoldoutTest(unittest.TestCase):
    def test_generated_ids_and_insertion_positions_are_unique(self):
        source, rows = controls()
        self.assertEqual(len(rows), 12)
        self.assertEqual(len({r["id"] for r in rows}), 12)
        for row in rows:
            name = row["id"].split("::")[1]
            self.assertTrue(source.splitlines()[row["anchor"]].startswith(f"theorem {name} "))

    def test_reports_portfolio_budget_losses(self):
        rows = [dict(id=key, outcomes={a: {"label": "closed" if success else "unchanged"}
                                      for a, success in zip(ARMS, flags, strict=True)})
                for key, flags in (("a", (True, False, False)), ("b", (False, True, True)))]
        out = build_summary(dict(rows=rows, gate={"a": "progressed", "b": "progressed",
                                                  "c": "rejected"}, source_sha256={}))
        self.assertEqual(out["combined_misses_vs_union"], ["a"])
        self.assertEqual(out["accepted"], dict(direct=1, ext=1, portfolio=1))
        self.assertEqual(out["screened"], 3)

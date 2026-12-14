import unittest

from discovery import textbook_shortlist as screen, textbook_width as width


def goal(i, family, name, statement):
    return dict(case=f"proofnet-{i}", name=f"{family}_{name}", family=family, sha256=str(i),
                fingerprint=screen.fingerprint(statement))


class WidthTest(unittest.TestCase):
    def test_width_order_balances_first_position(self):
        self.assertEqual([width.balanced_order(f"{i:02x}")[0] for i in range(4)],
                         list(width.WIDTHS))
        for i in range(4):
            self.assertEqual(set(width.balanced_order(f"{i:02x}")), set(width.WIDTHS))

    def test_freeze_screens_prior_and_copied_cases(self):
        old = {"proofnet-1"}
        candidates = [
            goal(1, "Artin", "exercise_4a", "True"),
            goal(2, "Artin", "exercise_4b", "False"),
            goal(3, "Artin", "exercise_7", "x = y"),
            goal(4, "Artin", "exercise_8", "x = y"),
            goal(5, "Artin", "exercise_9", "y = x"),
        ]
        rows = {r["case"]: r for r in candidates}
        seen = []

        def elaborate(row):
            seen.append(row["case"])
            return {"state": "elaborated"}

        manifest = width.freeze(rows, old, elaborate)
        self.assertEqual(seen, ["proofnet-3", "proofnet-5"])
        self.assertEqual(manifest["shortfalls"]["Axler"], 1)
        self.assertNotIn("Artin", manifest["shortfalls"])
        width.validate(manifest, rows, old)
        rows["proofnet-5"]["sha256"] = "modified"
        with self.assertRaisesRegex(ValueError, "cohort drift"):
            width.validate(manifest, rows, old)

    def test_screening_timeout_cannot_exclude_a_goal(self):
        r = goal(1, "Axler", "exercise_4", "True")
        with self.assertRaisesRegex(RuntimeError, "screening hit timeout"):
            width.freeze({r["case"]: r}, set(), lambda _: {"state": "timeout"})

    def test_paired_report_does_not_count_budget_as_a_proof(self):
        from discovery.textbook_width_report import summarize

        def record(a, b, c, d):
            return {"arms": {str(w): {"state": s, "proof_used_hint": w == 6}
                             for w, s in zip(width.WIDTHS, (a, b, c, d), strict=True)}}

        manifest = {"goals": [{"case": "a"}, {"case": "b"}]}
        cases = {"a": record("timeout", "budget", "rejected", "proved"),
                 "b": record("proved", "proved", "proved", "timeout")}
        summary = summarize(manifest, {"cases": cases})
        self.assertEqual(summary["counts"]["0"], {"timeout": 1, "proved": 1})
        self.assertEqual(summary["pairs"]["0->6"],
                         dict(gained=["a"], lost=["b"], proof_used_hint_on_gain=["a"]))
        with self.assertRaisesRegex(ValueError, "complete frozen cohort"):
            summarize(manifest, {"cases": {"a": cases["a"]}})

    def test_checkpoint_resume_rejects_changed_budget_or_arm_order(self):
        from pathlib import Path
        from tempfile import TemporaryDirectory

        with TemporaryDirectory() as temp:
            path = Path(temp) / "resume.json"
            metadata = {"seconds": 50}
            goals = [{"case": "a", "sha256": "02abcd"}]
            cases = {"a": {"order": [3, 6, 0, 1], "arms": {"3": {"state": "timeout"}}}}
            width.write_checkpoint(path, {**metadata, "cases": cases})
            self.assertEqual(width.restore(path, metadata, goals), cases)
            with self.assertRaisesRegex(ValueError, "environment mismatch"):
                width.restore(path, {"seconds": 30}, goals)
            cases["a"]["arms"]["0"] = {"state": "proved"}
            width.write_checkpoint(path, {**metadata, "cases": cases})
            with self.assertRaisesRegex(ValueError, "arm prefix"):
                width.restore(path, metadata, goals)

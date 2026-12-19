from pathlib import Path
import unittest
from unittest.mock import patch
from discovery import textbook_equal as e


class EqualBudgetTests(unittest.TestCase):
    row = dict(case="unit", statement=": False", prelude="", src_sha256="0")

    def test_every_open_residual_has_four_slots_per_arm(self):
        seen = []
        def check(lean, root, script, audited):
            seen.append(script)
            if not audited:
                return dict(state="elaborated")
            if e.SENTINEL in script:
                return dict(state="rejected", messages=[("information", "[apply] exact Nat.succ_ne_zero payload_that_must_not_execute")])
            return dict(state="rejected")
        with patch.object(e.tb, "check", side_effect=check):
            r = e.results("lean", Path("."), self.row)
        self.assertEqual(len(seen), 8)  # elaboration + 1 shared + 3 + 3
        self.assertEqual([1+len(r["arms"][k]) for k in e.ARMS], [4, 4])
        self.assertIn("apply Nat.succ_ne_zero", seen[-2])
        self.assertNotIn("payload_that_must_not_execute", seen[-2])
        self.assertEqual(sum(e.SENTINEL in s for s in seen), 1)

    def test_a_closed_scout_cannot_be_promoted(self):
        outcomes = [dict(state="elaborated"), dict(state="rejected"),
                    *(dict(state="rejected") for _ in range(3)), dict(state="proved")]
        with patch.object(e.tb,"check",side_effect=outcomes):
            with self.assertRaisesRegex(RuntimeError, "exploratory"):
                e.results("lean", Path("."), self.row)

import json
import unittest

from discovery import premise_pilot as p


class PremisePilotTests(unittest.TestCase):
    def test_outer_arrow_only(self):
        self.assertEqual(p.conclusion("∀ (f : Nat → Nat) (a : Nat), a < 4 → f a = 2"), "f a = 2")
        self.assertEqual(p.conclusion("∀ (f : Nat → Nat), Option.map f none = none"),
                         "Option.map f none = none")

    def test_direction_can_break_full_signature_tie(self):
        goal = "∀ (x y : Nat), x ≤ y → x < y + 1"
        catalog = [("backward", "∀ (a b : Nat), a < b + 1 → a ≤ b"),
                   ("forward", "∀ (a b : Nat), a ≤ b → a < b + 1")]
        self.assertEqual(p.overlap(p.tokens(goal), p.tokens(catalog[0][1])), 1)
        self.assertEqual(p.ordered(goal, catalog, "conclusion")[0], "forward")
        for policy in ("fixed", "lexical", "conclusion"):
            self.assertEqual(p.ordered(goal, catalog, policy), p.ordered(goal, catalog[::-1], policy))

    def test_frozen_fixture_has_four_families(self):
        goals = json.loads((p.HERE / "goals.json").read_text())
        catalog = json.loads((p.HERE / "catalog.json").read_text())
        self.assertEqual(len(goals), 12)
        self.assertEqual(len({row["family"] for row in goals}), 4)
        self.assertEqual(len({row["id"] for row in catalog}), 24)
        self.assertTrue({row["statement"] for row in goals}.isdisjoint(row["statement"] for row in catalog))

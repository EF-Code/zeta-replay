import unittest

from mine import HEADER
from rank_choices import prompts, summarize
from typed_choices import pool, summarize as coverage
from rollout_choices import metrics


class TypedChoiceTests(unittest.TestCase):
    def fixture(self):
        return {"id": "g", "family": "F", "state": "n : Nat\n⊢ n = n",
                "shortlist": [
                    {"tactic": "rfl", "label": "closed"},
                    {"tactic": "skip", "label": "unchanged"}]}

    def test_choice_order_balanced_and_outcomes_hidden(self):
        variants = list(prompts([self.fixture()], ["shortlist"]))
        self.assertEqual([x["order"] for x in variants], [[0, 1], [1, 0]])
        self.assertIn("A. rfl", variants[0]["prompt"])
        self.assertIn("B. rfl", variants[1]["prompt"])
        self.assertNotIn("unchanged", variants[0]["prompt"])

    def test_rollout_and_rotation_scoring(self):
        row = self.fixture()
        scores = [{"id": "g", "arm": "shortlist", "model": model,
                   "order": order, "logits": logits}
                  for order in ([0, 1], [1, 0]) for model, logits in
                  [("base", [1, 0]), ("adapter", [int(order[0] == 0), int(order[1] == 0)])]]
        result = summarize([row], ["shortlist"], scores)["shortlist"]["results"]
        self.assertEqual(result["base"]["closes"], 0.5)
        self.assertEqual(result["adapter"]["closes"], 1)
        self.assertEqual(metrics([row])["rescued_over_direct"], 1)
        self.assertEqual(coverage([row | dict(candidates=[], augmented=row["shortlist"])])
                         ["arms"]["shortlist"]["any_close"], 1)

    def test_header_keeps_punctuation_in_theorem_name(self):
        match = HEADER.match("theorem getElem?_surjective_iff {l : List α} : True := by")
        self.assertEqual(match["name"], "getElem?_surjective_iff")
        self.assertEqual(match["suffix"], " {l : List α} : True")

    def test_pool_never_reads_target_proof_or_later_symbols(self):
        source = "lemma earlier_goal (n : Nat) : n = n := by rfl\nlemma goal_future : True := by trivial"
        row = {"anchor": 1, "chosen": "exact hidden_answer", "name": "goal_future"}
        tactics = pool(row, source, "w : goal\n⊢ goal")
        self.assertIn("apply earlier_goal", tactics)
        self.assertIn("apply w", tactics)
        self.assertTrue(all("hidden_answer" not in t and "goal_future" not in t for t in tactics))


if __name__ == "__main__":
    unittest.main()

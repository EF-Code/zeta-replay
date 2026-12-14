"""Basic protocol regressions for the staged benchmark."""
import json
from pathlib import Path
import unittest

ROOT = Path(__file__).resolve().parents[1] / "experiments" / "lemma-staging"


class LemmaStagingProtocol(unittest.TestCase):
    def test_prompts_preserve_the_pair_without_reference_suffix(self):
        states = json.loads((ROOT / "states.json").read_bytes())
        prompts = json.loads((ROOT / "prompts.json").read_bytes())
        self.assertEqual(len({x["id"] for x in states}), 16)
        self.assertEqual(len(prompts), 32)
        for j, state in enumerate(states):
            app, res = prompts[2*j:2*j+2]
            self.assertEqual([app["id"], res["id"]], [state["id"]]*2)
            self.assertEqual([app["arm"], res["arm"]], ["apply", "residual"])
            self.assertEqual(state["residual"].count("⊢"), 1)
            self.assertIn(state["residual"], res["prompt"])
            self.assertIn("Candidate lemma:\nNone", res["prompt"])
            for item in (app, res):
                self.assertNotIn(state["reference_suffix"], item["prompt"])
                self.assertNotIn(state["prefix"], item["prompt"])


if __name__ == "__main__":
    unittest.main()

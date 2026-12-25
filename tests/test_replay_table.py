import unittest
from pathlib import Path
from unittest.mock import patch
from rl_env.replay_table import build
from rl_env.tasks import fixture_tasks
from rl_env.colab_policy import render

class ReplayTests(unittest.TestCase):
    def test_only_exact_reference_prefix_has_continuation(self):
        task=fixture_tasks(Path(__file__).resolve().parents[1])[1]
        def fake(t,actions,*args,**kwargs):
            if actions==t.oracle:return {"status":"solved","reward":1,"goals":[]}
            if not actions or actions in [t.oracle[:1],("rfl",)]:
                return {"status":"open","reward":0,"goals":["goal"]}
            return {"status":"invalid_proof","reward":0,"goals":[]}
        with patch("rl_env.replay_table.verify",side_effect=fake):
            result=build([task],["lean"],Path.cwd(),{},1)
        states=result["episodes"][0]["states"]
        self.assertEqual(states[0]["options"][0]["edge"],"next")
        self.assertEqual(next(o for o in states[0]["options"] if o["action"]=="rfl")["edge"],"uncovered")
        self.assertEqual(states[-1]["options"][0]["reward"],1)
        prompt=render(states[0],list(reversed(range(len(states[0]["options"])))))
        self.assertNotIn("uncovered",prompt)
        self.assertNotIn("reward",prompt)
    def test_infrastructure_error_never_becomes_negative_reward(self):
        task=fixture_tasks(Path(__file__).resolve().parents[1])[0]
        with patch("rl_env.replay_table.verify",return_value={"status":"infrastructure_error","reward":None}):
            with self.assertRaises(RuntimeError):build([task],["lean"],Path.cwd(),{},1)
if __name__=="__main__":unittest.main()

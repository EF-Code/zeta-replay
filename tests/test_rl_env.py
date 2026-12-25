import unittest
from unittest.mock import patch
from pathlib import Path
from rl_env.tasks import fixture_tasks, source_for, valid_action, verify, Episode
class EnvTests(unittest.TestCase):
    def test_exact_source_and_private_oracle(self):
        root=Path(__file__).resolve().parents[1]
        task=fixture_tasks(root)[1]
        self.assertEqual(task.oracle,("symm","exact h"))
        self.assertNotIn("oracle",task.public())
        self.assertTrue(source_for(task,()).endswith("#print axioms unicode_steps\n"))
        self.assertNotIn("  symm\n  exact h",source_for(task,()))
    def test_bounded_grammar(self):
        self.assertTrue(valid_action("rw [column, Nat.foo (smn := hb)]","target"))
        self.assertTrue(valid_action("induction p <;> simp [append, squares, *]","target"))
        for action in ("sorry","admit","exact target","exact New.target","rfl\n","import Lean","rfl; rfl","exact "+("a"*260)):
            self.assertFalse(valid_action(action,"target"),action)
    def test_bad_action_and_unavailable_verifier(self):
        t=fixture_tasks(Path(__file__).resolve().parents[1])[0]
        self.assertEqual(verify(t,("sorry",),["/nonexistent"],Path.cwd())["status"],"rejected_action")
        self.assertIsNone(verify(t,(),["/nonexistent"],Path.cwd())["reward"])
    def test_trajectory_is_transactional_and_summary_is_not_reward(self):
        task=fixture_tasks(Path(__file__).resolve().parents[1])[1]
        opened={"status":"open","reward":0,"goals":["goal"]}
        invalid={"status":"rejected_action","reward":0,"goals":[]}
        solved={"status":"solved","reward":1,"goals":[]}
        with patch("rl_env.tasks.verify",side_effect=[opened,invalid,solved]) as v:
            e=Episode(task,["lean"],Path.cwd())
            e.step("sorry","A claimed explanation")
            self.assertEqual(e.actions,())
            self.assertEqual(e.observation()["goals"],["goal"])
            self.assertEqual(e.history[0]["reasoning_summary"],"A claimed explanation")
            e.step("rfl","Another explanation")
            self.assertEqual(e.actions,("rfl",));self.assertTrue(e.observation()["done"])
            self.assertEqual(v.call_args.args[1],("rfl",))
if __name__=="__main__":unittest.main()

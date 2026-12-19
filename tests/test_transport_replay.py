import unittest
from discovery import transport_replay as r
from discovery import textbook_transfer as tb


class TransportReplayTests(unittest.TestCase):
    def test_replayer_constructs_masked_type_only_from_safe_ids(self):
        spec=r.replay_spec(dict(id="Example.instance'",module="Mathlib.Example"),False)
        self.assertEqual(spec["statement"], ": type_of% @Example.instance'")
        self.assertIn("attribute [-instance] Example.instance'",spec["prelude"])
        with self.assertRaises(ValueError):
            r.replay_spec(dict(id="Example.instance\n#check False",module="Mathlib.Example"),False)
        with self.assertRaises(ValueError):
            r.replay_spec(dict(id="Example.ok",module="Mathlib.Example\nopen Lean"),False)

    def test_public_selector_remains_strictly_additive(self):
        self.assertEqual(r.TACTICS["automatic"],r.TACTICS["native"]+"\n  | zr_auto_transport")
        self.assertEqual(tb.HEARTBEATS,250000)
        self.assertEqual(tb.SECONDS,50)

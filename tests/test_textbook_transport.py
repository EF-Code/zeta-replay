import unittest
from discovery import textbook_transport as t


class TransportProtocolTests(unittest.TestCase):
    def test_both_normalized_arms_share_one_rewrite(self):
        supplied = "rw [← hx] at h"
        scripts = t.scripts(supplied)
        self.assertEqual(set(scripts), set(t.ARMS))
        self.assertEqual(scripts["bare_instance"], "infer_instance")
        for k in ("normalize_native", "normalize_instance"):
            self.assertEqual(scripts[k].splitlines()[0], supplied)
            self.assertIn(t.NATIVE, scripts[k])
            self.assertEqual(scripts[k].count(supplied), 1)
        self.assertNotIn("infer_instance", scripts["normalize_native"])
        self.assertIn("infer_instance", scripts["normalize_instance"])

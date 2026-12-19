import unittest
from discovery import profile_transport_order as p


class TimingPoliciesTests(unittest.TestCase):
    def test_profiles_same_exact_branches(self):
        raw=p.ORDERINGS
        n=raw["native_first"].splitlines()
        t=raw["transport_first"].splitlines()
        self.assertEqual(n[:2], t[:2])
        self.assertCountEqual(n[2:], t[2:])
        self.assertEqual(n[-1],"  | zr_auto_transport")
        self.assertEqual(t[2],"  | zr_auto_transport")

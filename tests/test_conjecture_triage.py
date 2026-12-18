import unittest

from discovery import conjecture_triage as triage


class ConjectureTriageTests(unittest.TestCase):
    def test_frozen_panel_has_balanced_reference_free_candidates(self):
        rows = list(triage.candidates())
        self.assertEqual(len(rows), 72)
        self.assertEqual(len({r["id"] for r in rows}), 72)
        self.assertEqual(
            triage.digest(triage.encode(rows).encode()),
            "850068eec29f1275c0ec312af88495c0bb6fbf9178b5c3cf20ed958ce0788729",
        )
        for r in rows:
            self.assertIsNone(
                triage.check_box(r["a"], r["b"], r["degree"], r["n"], triage.SMALL)
            )

    def test_absence_of_small_witness_is_not_a_proof(self):
        self.assertIsNone(triage.check_box(1, 1, 2, 25, 2))
        x, y = triage.check_box(1, 1, 2, 25, 20)
        self.assertEqual(x*x + y*y, 25)

    def test_signed_cubic_counterexample(self):
        x, y = triage.check_box(1, 2, 3, 15, 3)
        self.assertTrue(x < 0 or y < 0)
        self.assertEqual(x**3 + 2*y**3, 15)

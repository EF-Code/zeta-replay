import json
import os
import unittest

from discovery import erdos_bench as bench
from discovery import erdos_compose as comp


class ErdosCompositionTests(unittest.TestCase):
    def test_cutoff_is_minimal_and_strict(self):
        for b in range(2, 9):
            for z in range(250):
                k = comp.cutoff(b, z)
                self.assertGreater(b ** k, z)
                if k:
                    self.assertLessEqual(b ** (k - 1), z)
        self.assertEqual(comp.cutoff(3, 27), 4)
        with self.assertRaises(ValueError):
            comp.cutoff(1, 10)

    def test_fixture_exercises_base_transfer_and_boundary(self):
        cases = json.loads(comp.FIXTURE.read_text())
        self.assertEqual(len({c["id"] for c in cases}), len(cases))
        self.assertEqual(sum(not c["expected_absent"] for c in cases), 3)
        self.assertTrue(any(c["partition"] == "changed_bases" for c in cases))

    @unittest.skipUnless(os.environ.get("LEAN_BIN"), "set LEAN_BIN to exercise Lean")
    def test_composition_ablation_rejects_boundary_falsehood(self):
        lean = os.environ["LEAN_BIN"]
        lib = comp.LIBRARY.read_text()
        def check(z, with_library):
            k, l = comp.cutoff(3, z), comp.cutoff(4, z)
            attempt = bench.source(comp.goal(3, 4, z), comp.reduced_proof(3, 4, z, k, l), "target")
            return bench.check(lean, (lib if with_library else "") + "\n" + attempt, ["target"])[0]
        self.assertTrue(check(62, True))
        self.assertFalse(check(62, False))
        self.assertFalse(check(27, True))

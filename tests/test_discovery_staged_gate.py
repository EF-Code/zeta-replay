import json
import unittest

from discovery import staged_gate as s, upstream_gate as g


class StagedGateTests(unittest.TestCase):
    def test_same_residual_budget_and_shared_finisher(self):
        for name in ("direct", "decomposed", "retrieved"):
            scripts = s.policy(name)
            self.assertEqual(len(scripts), s.CAP)
            self.assertTrue(all(x.endswith(s.FINISH) for x in scripts))
            self.assertEqual(sum("zr_retrieve" in x for x in scripts),
                             s.CAP if name == "retrieved" else 0)

    def test_fresh_ranges_do_not_repeat_the_previous_fixture(self):
        def ranges(manifest):
            return {(src["path"], tuple(goal["lines"])): goal
                    for src in json.loads(manifest.read_text())["sources"]
                    for goal in src["goals"]}
        prior = ranges(g.MANIFEST)
        newer = ranges(s.MANIFEST)
        self.assertEqual(len(newer), 31)
        self.assertEqual(set(prior) & set(newer),
                         {k for k, v in newer.items() if v["partition"] == "legacy"})

    def test_candidate_template_does_not_supply_diagnostic_lemma_names(self):
        library = s.LIBRARY.read_text()
        for name in ("Nat.shiftRight_le", "BitVec.getElem_sshiftRight", "BitVec.msb_allOnes"):
            self.assertNotIn(name, library)
            for arm in ("direct", "decomposed", "retrieved"):
                self.assertNotIn(name, "".join(s.policy(arm)))

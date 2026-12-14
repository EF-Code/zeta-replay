"""Protocol regressions independent of checkpoint availability."""
import importlib.util
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

root = Path(__file__).resolve().parents[1] / "experiments" / "lemma-oracle"
spec = importlib.util.spec_from_file_location("oracle_check", root / "check.py")
oracle = importlib.util.module_from_spec(spec)
with patch.object(sys, "path", [str(root), *sys.path]):
    spec.loader.exec_module(oracle)


class LemmaOracleProtocol(unittest.TestCase):
    def test_four_disjoint_families_and_matched_states(self):
        prompts = json.loads((root / "prompts.json").read_bytes())
        self.assertEqual(len(oracle.CASES), 16)
        self.assertEqual(len(prompts), 48)
        self.assertEqual(len({c[0] for c in oracle.CASES}), 16)
        self.assertEqual(set(oracle.Counter(c[1] for c in oracle.CASES).values()), {4})
        for i, (id_, family, _, _, good, related, _) in enumerate(oracle.CASES):
            triplet = prompts[3*i:3*i + 3]
            self.assertEqual([(p["id"], p["family"], p["arm"]) for p in triplet],
                             [(id_, family, arm) for arm in oracle.ARMS])
            blocks = [p["prompt"].partition("\n\nCandidate lemma:\n") for p in triplet]
            self.assertEqual(len({p[0] for p in blocks}), 1)
            self.assertEqual(len({p[2].rsplit("\n\n", 1)[-1] for p in blocks}), 1)
            self.assertTrue(blocks[0][2].startswith("None\n"))
            self.assertTrue(blocks[1][2].startswith(related))
            self.assertTrue(blocks[2][2].startswith(good))

    def test_format_and_axiom_guards(self):
        for bad in ("", "sorry", "exact (by admit)", "rfl\n#eval 2",
                    "exact (by run_tac pure ())", "rfl\naxiom trick : False"):
            self.assertIsNone(oracle.candidate(bad))
        self.assertEqual(oracle.candidate("```lean\nexact h\n```"), "exact h")
        self.assertTrue(oracle.accepted(0, "'zetaOracle' depends on axioms: [propext, Classical.choice]\n"))
        self.assertFalse(oracle.accepted(0, "'zetaOracle' depends on axioms: [sorryAx]\n"))
        self.assertFalse(oracle.accepted(1, "'zetaOracle' does not depend on any axioms\n"))

    def test_error_on_incomplete_matrix(self):
        from tempfile import TemporaryDirectory
        with TemporaryDirectory() as d:
            file = Path(d) / "partial.json"
            oracle.dump(file, {"metadata": {"seeds": [0]}, "rows": []})
            with self.assertRaisesRegex(ValueError, "incomplete"):
                oracle.score("lean", file, Path(d) / "scores.json")

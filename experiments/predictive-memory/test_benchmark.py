import unittest
import numpy as np

from benchmark import (
    LANES, PERM, READS, SLOTS, episode, reader_ranks, retain, train,
)


class TestMemory(unittest.TestCase):
    def test_predictor_learns_opaque_cue_mapping(self):
        self.assertEqual(tuple(train(410).argmax(axis=1)), PERM)
        self.assertLess(np.count_nonzero(train(410, True).argmax(axis=1) == PERM), LANES)

    def test_learned_writer_cannot_see_query(self):
        scores = train(410), train(410, True)
        cue, goal, entries, _ = episode(11003, "stable_cue")
        for arm in ("predictive", "blend", "shuffled", "recent"):
            a, _ = retain(entries, cue, goal, scores, arm, "structure")
            b, _ = retain(entries, cue, (999, 1000), scores, arm, "structure")
            self.assertEqual(a, b)

    def test_reader_recovers_bridge_when_all_edges_available(self):
        _, goal, entries, necessary = episode(11004, "stable_cue")
        ranks = reader_ranks(entries, goal)
        top = sorted(entries, key=ranks.__getitem__, reverse=True)[:3]
        self.assertEqual({(r.x, r.y) for r in top}, necessary)

    def test_comparison_respects_caps(self):
        scores = train(410), train(410, True)
        cue, goal, entries, _ = episode(11003, "stable_cue")
        for arm in ("recent", "similarity", "structural", "predictive", "shuffled", "blend"):
            for reader in ("structure", "endpoints"):
                resident, fetched = retain(entries, cue, goal, scores, arm, reader)
                self.assertEqual(len(resident), SLOTS)
                self.assertEqual(len(fetched), READS)
                self.assertTrue(set(fetched) <= set(resident))


if __name__ == "__main__":
    unittest.main()

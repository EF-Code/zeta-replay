import unittest

from discovery.textbook_premise_index import parse_rank


class PremiseIndexTest(unittest.TestCase):
    def test_preserves_order_and_units(self):
        rank = parse_rank([
            ["information", "zr-retrieval top=[A.first,\n A.second]"],
            ["information", "zr-rank raw_heartbeats=3141592 elapsed_ns=2718281828"],
        ])
        self.assertEqual(rank, {
            "ranked_names": ["A.first", "A.second"],
            "rank_raw_heartbeats": 3141592,
            "rank_elapsed_ns": 2718281828,
        })

    def test_empty_ranking_is_distinct_from_missing_measurement(self):
        self.assertEqual(parse_rank([
            ["information", "zr-retrieval top=[]"],
            ["information", "zr-rank raw_heartbeats=0 elapsed_ns=1"],
        ])["rank_raw_heartbeats"], 0)
        self.assertIsNone(parse_rank([["error", "import or toolchain mismatch"]])[
            "rank_raw_heartbeats"
        ])

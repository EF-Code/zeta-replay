import hashlib, json, unittest
from pathlib import Path
from rl_env.heldout_policy import TABLE_SHA, permutations, rows_for, summary, validate_table, heuristics
from rl_env.heldout_replay import task_specs, task_for

ROOT=Path(__file__).resolve().parents[1]/"experiments/heldout-replay"
class TestHeldout(unittest.TestCase):
    def setUp(self):
        raw=(ROOT/"table.json").read_bytes()
        self.assertEqual(hashlib.sha256(raw).hexdigest(),TABLE_SHA)
        self.table=json.loads(raw)
    def test_specs(self):
        specs=task_specs(ROOT/"spec.json")
        self.assertEqual(hashlib.sha256((ROOT/"spec.json").read_bytes()).hexdigest(),self.table["spec_sha256"])
        self.assertEqual(len([task_for(x) for x in specs]),24)
        validate_table(self.table)
    def test_balanced_paired_order(self):
        rows=rows_for(self.table)
        self.assertEqual(len(rows),212)
        self.assertEqual(rows,rows_for(self.table))
        for e in self.table["episodes"]:
            for i in range(len(e["states"])):
                self.assertEqual({p.index(0) for p in permutations(e["name"],i)},set(range(4)))
    def test_oracle_and_controls(self):
        rows=rows_for(self.table)
        self.assertEqual(summary(self.table,rows,[r["order"].index(0) for r in rows])["solved"],96)
        expected={"first":11,"shortest":8,"longest":10,"lexical_overlap":10}
        self.assertEqual({k:summary(self.table,rows,v)["solved"] for k,v in heuristics(rows).items()},expected)

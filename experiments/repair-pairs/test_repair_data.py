import hashlib
import json
from pathlib import Path
import unittest

from cases import values

DATA = Path(__file__).parent / "data"

class RepairDataTests(unittest.TestCase):
    def test_split_disjoint_and_integrity(self):
        manifest=json.loads((DATA/"manifest.json").read_text())
        all_ids=set()
        group_split={}
        for split in ("train","validation","control"):
            path=DATA/(split+".jsonl")
            self.assertEqual(hashlib.sha256(path.read_bytes()).hexdigest(),manifest["file_sha256"][path.name])
            cases={}
            for r in map(json.loads,path.read_text().splitlines()):
                self.assertNotIn(r["id"],all_ids)
                all_ids.add(r["id"])
                self.assertEqual(split,r["split"])
                self.assertEqual(split,group_split.setdefault(r["group"],split))
                self.assertNotIn("sorryAx",r["chosen_axioms"])
                self.assertNotEqual(r["chosen"],r["rejected"])
                goal=r["id"].removesuffix("-"+r["failure_type"])
                cases.setdefault(goal,[]).append(r)
            self.assertEqual(len(cases),sum(r["split"]==split for r in values()))
            for twins in cases.values():
                self.assertEqual(len(twins),2)
                self.assertEqual(twins[0]["prompt"],twins[1]["prompt"])
                self.assertEqual(twins[0]["chosen"],twins[1]["chosen"])
                self.assertEqual({r["failure_type"] for r in twins},{"open_goals","type_mismatch"})

    def test_training_export_uses_only_train_and_never_checker_text(self):
        import tempfile
        from export_train import export
        with tempfile.TemporaryDirectory() as work:
            out=Path(work)
            self.assertEqual(export(DATA,out),(60,120))
            for name,fields in (("sft",{"messages"}),("dpo",{"prompt","chosen","rejected"})):
                for line in (out/(name+".jsonl")).read_text().splitlines():
                    self.assertEqual(set(json.loads(line)),fields)

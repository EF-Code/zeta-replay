import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

from discovery.transfer import (
    BOUND, SOURCE, SOURCE_SHA, TRANSFORMS, laws, matched_prefixes, summary, words,
)

ROOT = Path(__file__).resolve().parents[1]


class CrossFamilyTests(unittest.TestCase):
    def setUp(self):
        raw = SOURCE.read_bytes()
        self.assertEqual(hashlib.sha256(raw).hexdigest(), SOURCE_SHA)
        self.priority = json.loads(raw)["cold"]["screen_witnesses"]
        self.domain = list(words(0, BOUND))

    def test_exact_ordered_controls(self):
        controls = list(matched_prefixes(self.priority, self.domain))
        self.assertEqual(len(controls), 24)
        self.assertEqual(len(set(controls)), 24)
        self.assertIn(tuple(self.priority), controls)
        for prefix in controls:
            self.assertEqual(list(map(len, prefix)), list(map(len, self.priority)))
            self.assertEqual(len(set(prefix)), len(prefix))

    def test_priority_cannot_change_survivor_set(self):
        for family in TRANSFORMS:
            book = laws(family)
            _, cold = summary(book, self.domain, [])
            _, seen = summary(book, self.domain, self.priority)
            survivors = lambda rows: {r["id"] for r in rows if r["witness"] is None}
            self.assertEqual(len({law.name for law in book}), len(book))
            self.assertEqual(survivors(cold), survivors(seen))
            for prefix in matched_prefixes(self.priority, self.domain):
                _, control = summary(book, self.domain, prefix)
                self.assertEqual(survivors(cold), survivors(control))

    @unittest.skipUnless(os.environ.get("LEAN_BIN"), "set LEAN_BIN to exercise Lean")
    def test_kernel_reproduction(self):
        self.assertTrue(shutil.which(os.environ["LEAN_BIN"]))
        with tempfile.TemporaryDirectory() as tmp:
            result = Path(tmp) / "run"
            subprocess.run([sys.executable, "-m", "discovery.transfer", "--lean", os.environ["LEAN_BIN"],
                            "--out", str(result)], cwd=ROOT, check=True, capture_output=True)
            r = json.loads((result / "run.json").read_text())
            for key, family in r["families"].items():
                self.assertEqual(len(family["proven"]), 3)
                self.assertTrue(family["refuted"])
                self.assertFalse(any(row["status"] == "unresolved" for row in family["candidates"]))
                self.assertEqual(hashlib.sha256((result / f"{key}.lean").read_bytes()).hexdigest(),
                                 family["certificate_sha256"])
                subprocess.run([os.environ["LEAN_BIN"], str(result / f"{key}.lean")],
                               cwd=ROOT, check=True, capture_output=True)

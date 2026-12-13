import hashlib
from pathlib import Path
import tempfile
import unittest

from discovery import upstream_gate as u


class UpstreamGateTests(unittest.TestCase):
    def test_router_uses_only_statement_features(self):
        self.assertEqual(u.choose("(x : BitVec 16) : x >>> n = 0"), "bitvector")
        self.assertEqual(u.choose(": (an : Int) < bn ↔ an < bn"), "cast")
        self.assertEqual(u.choose(": (fun x => x * x) = (fun y => y * y)"), "ac")
        self.assertEqual(u.choose("(xs : List Nat) : 0 < xs.length → xs ≠ []"), "premise")

    def test_source_digest_and_proof_separation(self):
        data = b"example : True := by\n  trivial\n"
        manifest = {"sources": [{"path":"One.lean","sha256":hashlib.sha256(data).hexdigest(),
                                  "family":"fixture","prelude_lines":None,
                                  "goals":[{"id":"one","lines":[1,2]}]}]}
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            src = root / "One.lean"
            src.write_bytes(data)
            row, = u.ingest(root, manifest)
            self.assertEqual(row["statement"], ": True")
            script = u.render(row, "  assumption", "candidate")
            self.assertNotIn("  trivial", script)
            src.write_bytes(data + b"-- change\n")
            with self.assertRaisesRegex(ValueError, "source digest mismatch"):
                list(u.ingest(root, manifest))

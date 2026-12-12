import json
import tempfile
import unittest
from pathlib import Path

from scripts.build_dataset import audit_dependencies, build, digest, sanitize


def row(source, tactic, before="a : Nat\n⊢ a = a", after="no goals"):
    start = source.index(tactic.encode())
    return {"start_byte": start, "end_byte": start + len(tactic.encode()), "tactic": tactic,
            "goal_before": before, "goal_after": after, "declaration": "demo"}


class DatasetTests(unittest.TestCase):
    def test_canonical_utf8_span_and_branch_filter(self):
        source = "α\nfirst | contradiction | rfl\n".encode()
        outer = row(source, "first | contradiction | rfl")
        rejected = row(source, "contradiction", "state", "state")
        self.assertEqual(sanitize([outer, rejected, row(source, "rfl")], source), [outer])

    def test_ambiguous_transition_is_dropped(self):
        source = b"exact h"
        self.assertEqual(sanitize([row(source, "exact h"), row(source, "exact h", "different")], source), [])

    def test_failed_byte_check(self):
        with self.assertRaisesRegex(ValueError, "does not match"):
            sanitize([dict(row(b"exact h", "exact h"), tactic="exact x")], b"exact h")

    def test_transitive_import_leak(self):
        with self.assertRaisesRegex(ValueError, "split leakage"):
            audit_dependencies({"A": {"split": "train", "imports": ["B"]},
                                "B": {"split": "context", "imports": ["C"]},
                                "C": {"split": "test", "imports": []}})

    def test_unknown_import_fails_closed(self):
        with self.assertRaisesRegex(ValueError, "incomplete import"):
            audit_dependencies({"A": {"split": "train", "imports": ["B"]}})

    def test_same_example_cross_split_rejected(self):
        with tempfile.TemporaryDirectory() as root:
            path = Path(root)
            modules = {}
            for mod, split in [("Alpha", "train"), ("Beta", "test")]:
                source = b"rfl\n"
                filename = f"{mod}.lean"
                (path / filename).write_bytes(source)
                (path / f"{mod}.jsonl").write_text(json.dumps(row(source, "rfl")))
                modules[mod] = {"split": split, "imports": [], "file": filename, "sha256": digest(source)}
            with self.assertRaisesRegex(ValueError, "duplicate goal/tactic"):
                build({"source_commit": "a" * 40, "source_repository": "example", "modules": modules}, path, path)


if __name__ == "__main__":
    unittest.main()

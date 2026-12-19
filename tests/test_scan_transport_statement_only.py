import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch
from discovery import scan_transport_statement_only as s


class StatementOnlyTests(unittest.TestCase):
    def test_selection_ignores_proof_body_tactics(self):
        rel = "Mathlib/Data/Set/Finite/Demo.lean"
        module = "Mathlib.Data.Set.Finite.Demo"
        with tempfile.TemporaryDirectory() as path:
            root=Path(path)
            p=root/rel
            p.parent.mkdir(parents=True)
            header="namespace Toy\ninstance demo {α : Type} [Finite α] : Finite (α × α) := by\n"
            with patch.object(s.subprocess,"check_output",return_value=s.PIN+"\n"):
                p.write_text(header+"  infer_instance\nend Toy\n")
                a=s.inventory(root,[module],[])["selected"]
                p.write_text(header+"  exact anotherCompletelyDifferentTacticBody\nend Toy\n")
                b=s.inventory(root,[module],[])["selected"]
            self.assertEqual([r["id"] for r in a], ["Toy.demo"])
            self.assertEqual([r["id"] for r in a], [r["id"] for r in b])
            self.assertEqual(a[0]["header_sha256"],b[0]["header_sha256"])
            self.assertNotEqual(a[0]["source_sha256"],b[0]["source_sha256"])

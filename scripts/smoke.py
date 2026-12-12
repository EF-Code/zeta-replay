"""Run a round-trip extraction, curation, and fail-closed acceptance check."""
import json
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scripts.build_dataset import build, digest  # noqa: E402


def main():
    root = Path(__file__).resolve().parents[1]
    with tempfile.TemporaryDirectory(prefix="zetareplay-") as directory:
        out = Path(directory)
        base = ["lean", "--run", str(root / "lean/Extract.lean")]
        mod = "ZetaReplay.Smoke"
        subprocess.run([*base, str(root / "tests/Smoke.lean"), mod, str(out / f"{mod}.jsonl")], check=True)
        raw = (out / f"{mod}.jsonl").read_text().splitlines()
        source = (root / "tests/Smoke.lean").read_bytes()
        # Fixture-only sentinel; no upstream provenance claim.
        fixture = {"source_repository": "local-test-fixture", "source_commit": "0" * 40,
                   "modules": {mod: {"split": "train", "imports": ["Lean"], "file": "tests/Smoke.lean",
                                     "sha256": digest(source)},
                               "Lean": {"split": "context", "imports": []}}}
        rows = build(fixture, root, out)
        assert len(rows) == 4, json.dumps(rows)
        assert not any(row["tactic"] == "contradiction" for row in rows)
        invalid = out / "invalid.jsonl"
        attempt = subprocess.run([*base, str(root / "tests/Invalid.lean"), "ZetaReplay.Invalid", str(invalid)],
                                 capture_output=True, text=True)
        assert attempt.returncode == 1 and "sorry" in attempt.stderr and not invalid.exists(), attempt
        print(f"{len(raw)} raw fixture transitions; {len(rows)} curated; incomplete proof rejected")


if __name__ == "__main__":
    main()

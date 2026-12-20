"""Preregister or replay a larger, module-disjoint statement-only cohort."""
import argparse
import json
from pathlib import Path
import sys

from . import scan_transport_statement_only as scanner
from . import textbook_auto_statement_only as runner

DIRECTORY = Path("experiments/textbook-statement-replication")
SALT = "zr-statement-only-class-replication-v1"
MAX_CASES = 30
PER_AREA = 6
PER_CLASS = 8


def configure():
    scanner.SALT, scanner.LIMIT = SALT, MAX_CASES
    scanner.PER_AREA, scanner.PER_CLASS = PER_AREA, PER_CLASS


def modules_in(value):
    if isinstance(value, dict):
        for key, val in value.items():
            if isinstance(val, str):
                if key == "source" and val.startswith("Mathlib/") and val.endswith(".lean"):
                    yield val
                if key == "module" and val.startswith("Mathlib."):
                    yield val.replace(".", "/") + ".lean"
            if isinstance(val, (dict, list)):
                yield from modules_in(val)
    elif isinstance(value, list):
        for row in value:
            yield from modules_in(row)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("freeze", "run"))
    parser.add_argument("--mathlib", type=Path, required=True)
    parser.add_argument("--lean")
    parser.add_argument("--out", type=Path)
    parser.add_argument("--transport-gate", action="store_true")
    args = parser.parse_args()
    configure()
    directory = DIRECTORY
    if args.transport_gate:
        directory = Path("experiments/textbook-transport-gate")
        scanner.SALT = "zr-local-class-rewrite-gate-v1"
        scanner.AREAS += ("Topology/Connected", "MeasureTheory/Constructions",
                          "Data/Set/Countable", "CategoryTheory/Limits", "Combinatorics/Enumerative")
    manifest_file = directory / "manifest.json"
    exclusion_file = directory / "prior-modules.json"
    if args.action == "freeze":
        if manifest_file.exists() or exclusion_file.exists():
            parser.error("Do not replace a frozen cohort.")
        earlier = sorted({module for f in Path("experiments").glob("textbook*/*manifest.json")
                          if f.parent != directory
                          for module in modules_in(json.loads(f.read_text()))})
        available = sorted({p.relative_to(args.mathlib).as_posix()[:-5].replace("/", ".")
                            for area in scanner.AREAS
                            for p in (args.mathlib / "Mathlib" / area).rglob("*.lean")})
        manifest = scanner.inventory(args.mathlib, available, earlier)
        if len(manifest["selected"]) <= 10:
            parser.error("The frozen selection did not yield a larger cohort.")
        for file, data in ((exclusion_file, {"selected": [{"source": m} for m in earlier]}),
                           (manifest_file, manifest)):
            with file.open("x") as out:
                json.dump(data, out, indent=2)
                out.write("\n")
        print(f"{len(manifest['selected'])} of {manifest['eligible']} eligible; {len(earlier)} prior modules")
        return
    if not args.lean or not args.out:
        parser.error("run requires --lean and --out")
    sys.argv = [sys.argv[0], "--mathlib", str(args.mathlib), "--lean", args.lean,
                "--manifest", str(manifest_file), "--prior-wide", str(exclusion_file),
                "--out", str(args.out)]
    if args.transport_gate:
        sys.argv += ["--gate", "lean/ZrTransportGate.lean"]
    runner.main()


if __name__ == "__main__":
    main()

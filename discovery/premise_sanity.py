"""Check how many pilot goals ordinary Lean automation already proves."""
import argparse
import json
import os
from pathlib import Path
import shutil

from discovery import erdos_bench as gate, premise_pilot as pilot, recursive as core


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    lean = shutil.which(args.lean)
    if lean is None:
        parser.error("Lean executable not found")
    lean = os.path.abspath(lean)
    targets = json.loads((pilot.HERE / "goals.json").read_text())
    cases = []
    for case in targets:
        name = "builtins_" + case["id"]
        attempts = []
        for tactic in ("intros; simp_all", "intros; omega", "intros; grind"):
            code = gate.source(case["statement"], tactic, name)
            ok, reason = gate.check(lean, code, [name])
            attempts.append({"tactic": tactic, "accepted": ok, "message": reason})
            if ok:
                break
        cases.append({"id": case["id"], "proved": ok, "attempts": attempts})
        print(case["id"], ok, flush=True)
    args.out.mkdir(exist_ok=True, parents=True)
    core.write(args.out, "builtin-check.json", core.canonical({
        "solved": sum(c["proved"] for c in cases), "cases": cases, "catalog_available": False,
        "check_budget": 3, "heartbeat_limit": 150000, "timeout_seconds": gate.TIMEOUT,
    }))


if __name__ == "__main__":
    main()

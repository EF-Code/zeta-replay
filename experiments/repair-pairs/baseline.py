"""Measure how many pilot goals a fixed Core Lean tactic closes."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import subprocess
import tempfile

from build import ALLOWED_AXIOMS, scripts
from cases import values

TACTIC = "first | assumption | rfl | solve_by_elim (maxDepth := 6)"

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean", required=True)
    p.add_argument("--out", type=Path, required=True)
    a = p.parse_args()
    rows = list(values())
    src, starts = scripts([dict(r, chosen=TACTIC) for r in rows], "chosen")
    with tempfile.TemporaryDirectory() as tmp:
        f = Path(tmp) / "baseline.lean"
        f.write_text(src)
        proc = subprocess.run([a.lean, "--json", str(f)], capture_output=True, text=True, timeout=120)
    if proc.stderr.strip():
        raise ValueError("unexpected baseline stderr")
    docs = [json.loads(s) for s in proc.stdout.splitlines() if s]
    if any(not starts[0]<=m["pos"]["line"]<starts[-1] for m in docs):
        raise ValueError("unexpected baseline scope")
    totals, wins = Counter(), Counter()
    decisions = []
    for i,row in enumerate(rows):
        ms = [m for m in docs if starts[i] <= m["pos"]["line"] < starts[i+1]]
        audit = [m["data"] for m in ms if f"'repair_{i:03d}'" in m["data"]]
        if len(audit) != 1 or sum(m["kind"]=="trace" for m in ms)!=1:
            raise ValueError((i,ms))
        accepted = not any(m["severity"] == "error" for m in ms)
        axioms = re.search(r"depends on axioms: \[([^\]]+)\]", audit[0])
        if accepted and axioms and not {a.strip() for a in axioms[1].split(",")} <= ALLOWED_AXIOMS:
            raise ValueError((i,audit))
        if accepted and not axioms and "does not depend on any axioms" not in audit[0]:
            raise ValueError((i,audit))
        for key in (row["family"],"total"):
            totals[key] += 1
            wins[key] += int(accepted)
        decisions.append({"id":row["id"],"accepted":accepted})
    counts={k:{"accepted":wins[k],"goals":v} for k,v in totals.items()}
    a.out.write_text(json.dumps({"tactic":TACTIC,"counts":counts,"rows":decisions},indent=2)+"\n")
    print(counts)

if __name__ == "__main__":
    main()

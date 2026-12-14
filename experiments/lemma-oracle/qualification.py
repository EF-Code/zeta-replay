"""Post hoc diagnostic: qualify only an unresolved supplied-lemma basename."""
import argparse
import json
from pathlib import Path
import re

from check import CASES, accepted, candidate, check, dump


def qualified_repairs(lean, scored):
    names = {case[0]: case[4] for case in CASES}
    cases = {case[0]: case for case in CASES}
    repairs = []
    for row in scored["attempts"]:
        if row["arm"] != "oracle" or row["accepted"]:
            continue
        full = names[row["id"]]
        short = full.rsplit(".", 1)[-1]
        if f"Unknown identifier `{short}`" not in row["checker_log"]:
            continue
        body = candidate(row["completion"])
        if body is None:
            continue
        # The model already wrote the correct unqualified basename, and the
        # checker confirmed it was unresolved. Do not replace any other name.
        repaired, count = re.subn(r"(?<![\w.])" + re.escape(short) + r"(?![\w.?!])", full, body)
        if count:
            status, log = check(lean, cases[row["id"]], repaired)
            repairs.append({"id": row["id"], "model": row["model"], "seed": row["seed"],
                            "from": short, "to": full, "repaired": repaired,
                            "accepted": accepted(status, log), "checker_log": log})
    return repairs


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean", default="lean")
    p.add_argument("scores", type=Path)
    p.add_argument("output", type=Path)
    args = p.parse_args()
    rows = qualified_repairs(args.lean, json.loads(args.scores.read_bytes()))
    dump(args.output, {"diagnostic": "qualify only a checker-reported missing oracle basename",
                       "repairs": rows})
    print(f"Repairs accepted: {sum(r['accepted'] for r in rows)}/{len(rows)}")

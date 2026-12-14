"""Reduce the recorded structural portfolio to four fixed choices."""
import argparse
import json
from pathlib import Path

from typed_choices import write


def menu(choices, trials):
    indexed = {r["id"]: r for r in trials}
    if len(indexed) != len(trials) or set(indexed) != {r["id"] for r in choices}:
        raise ValueError("mismatched trial IDs")
    for r in choices:
        status = {t["prefix"]: t["outcome"] for t in indexed[r["id"]]["trials"]}
        rw = next((t for t in status if t.startswith("rw [← ") and status[t] != "rejected"),
                  "congr 1")
        yield {k:r[k] for k in ("id","family","line","state")} | {
            "shortlist": [dict(tactic=t,label=status[t]) for t in ("skip", "ext", "simp_all", rw)]}


def main():
    p=argparse.ArgumentParser(description=__doc__)
    for n in ("choices","trials","out"):
        p.add_argument("--"+n,type=Path,required=True)
    a=p.parse_args()
    rows=list(menu(json.loads(a.choices.read_text()),json.loads(a.trials.read_text())))
    a.out.parent.mkdir(parents=True,exist_ok=True)
    write(a.out,rows)


if __name__=="__main__":
    main()

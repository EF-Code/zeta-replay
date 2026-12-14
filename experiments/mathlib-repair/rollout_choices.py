"""Replay checked choices with one fixed-budget residual solver, including skip."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess

from mine import FILES, REV, select
from rank_choices import summarize
from typed_choices import NEW, inspect, write

# Each alternative must close its assigned goal; otherwise first backtracks.
SOLVER = """try
  all_goals
    first
    | (assumption <;> done)
    | (rfl <;> done)
    | (solve_by_elim (maxDepth := 3) <;> done)
    | (simp <;> done)
    | (omega <;> done)"""


def check_family(lean, mathlib, family, rows):
    raw = (mathlib / family).read_bytes()
    if raw != subprocess.check_output(["git", "-C", str(mathlib), "show", f"{REV}:{family}"]):
        raise ValueError("dirty source: " + family)
    source = raw.decode()
    refs = {r["id"]: r for r in select(source, family, len(rows))}
    if set(refs) != {r["id"] for r in rows}:
        raise ValueError("cohort drift: " + family)
    cases = [(refs[r["id"]], c["tactic"] + "\n" + SOLVER) for r in rows for c in r["shortlist"]]
    checked = iter(inspect(lean, source, cases, audit=True))
    out = []
    for r in rows:
        options = []
        for c in r["shortlist"]:
            outcome = next(checked)
            if outcome["state"] != r["state"]:
                raise ValueError("state drift: " + r["id"])
            if outcome["label"] == "rejected":
                raise RuntimeError(("a checked tactic failed with rollout", r["id"], c["tactic"]))
            options.append(c | dict(initial_label=c["label"], label=outcome["label"],
                                    residual=outcome["residual"]))
        out.append(dict(id=r["id"], family=family, line=r["line"], state=r["state"], shortlist=options))
    return out


def metrics(rows):
    direct = [r["shortlist"][-1]["label"] == "closed" for r in rows]
    can = [any(c["label"] == "closed" for c in r["shortlist"]) for r in rows]
    first = [r["shortlist"][0]["label"] == "closed" for r in rows]
    assert all((not d) or a for d, a in zip(direct, can, strict=True))
    return dict(goals=len(rows), direct_closes=sum(direct), first_then_solve=sum(first),
                oracle_closes=sum(can), rescued_over_direct=sum(a and not d for a,d in zip(can,direct,strict=True)),
                first_loses_direct=sum(d and not f for d,f in zip(direct,first,strict=True)),
                checked_branches=sum(len(r["shortlist"]) for r in rows))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("mathlib", "choices", "out", "logits"):
        p.add_argument("--" + name, type=Path, required=name!="logits")
    p.add_argument("--lean", required=True)
    a = p.parse_args()
    import hashlib
    if subprocess.check_output(["git", "-C", str(a.mathlib), "rev-parse", "HEAD"], text=True).strip() != REV:
        raise ValueError("unexpected Mathlib pin")
    raw = a.choices.read_bytes()
    rows = json.loads(raw)
    FILES.update(NEW)
    families = list(dict.fromkeys(r["family"] for r in rows))
    checked = []
    with ThreadPoolExecutor(2) as ex:
        futures = [ex.submit(check_family, a.lean, a.mathlib, f, [r for r in rows if r["family"] == f])
                   for f in families]
        for task in futures:
            checked.extend(task.result())
    stats = metrics(checked) | dict(by_family={f: metrics([r for r in checked if r["family"] == f])
                                             for f in families})
    if a.logits:
        payload = json.loads(a.logits.read_bytes())
        if payload["metadata"]["choices_sha256"] != hashlib.sha256(raw).hexdigest():
            raise ValueError("score receipt does not match choices")
        stats["ranked"] = summarize(checked, ["shortlist"],
                                    [r for r in payload["scores"] if r["arm"]=="shortlist"])
    a.out.mkdir(parents=True, exist_ok=True)
    write(a.out / "rollouts.json", checked)
    write(a.out / "rollout-summary.json", stats)
    print(json.dumps(stats), flush=True)


if __name__ == "__main__":
    main()

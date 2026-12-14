"""Compare fixed structural/rewrite prefixes against the same direct solver."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path

from mine import FILES, select
from rollout_choices import SOLVER
from typed_choices import NEW, inspect, pool, write

PREFIXES = ("ext", "ext x", "ext x <;> simp", "simp_all", "constructor <;> intro h",
            "congr 1", "grind")
RESIDUAL = SOLVER + "\ntry grind"


def run_family(a, name, rows):
    import subprocess
    from mine import REV
    raw = (a.mathlib / name).read_bytes()
    if raw != subprocess.check_output(["git", "-C", str(a.mathlib), "show", f"{REV}:{name}"]):
        raise ValueError("dirty source: " + name)
    source = raw.decode()
    refs = {r["id"]: r for r in select(source, name, len(rows))}
    if set(refs) != {r["id"] for r in rows}:
        raise ValueError("cohort drift")
    cases = []
    keys = []
    for r in rows:
        rr = refs[r["id"]]
        # Reuse the deterministic prior-name shortlist. No reference code enters the pool.
        names = [t[6:] for t in pool(rr, source, r["state"]) if t.startswith("apply ")][:12]
        tactics = ["skip"] + list(PREFIXES)
        for name_ in names:
            tactics.extend([f"rw [{name_}]", f"rw [← {name_}]", f"simp only [{name_}]"])
        for t in dict.fromkeys(tactics):
            cases.append((rr, t + "\n" + RESIDUAL))
            keys.append((r, t))
    checked = []
    for start in range(0, len(cases), 48):
        checked.extend(inspect(a.lean, source, cases[start:start+48], audit=True))
    out = {r["id"]: dict(id=r["id"], family=name, line=r["line"], trials=[]) for r in rows}
    for (r, t), obs in zip(keys, checked, strict=True):
        if obs["state"] != r["state"]:
            raise ValueError("state drift: " + r["id"])
        out[r["id"]]["trials"].append(dict(prefix=t, outcome=obs["label"]))
    return list(out.values())


def metrics(rows):
    winners = Counter(t["prefix"] for r in rows for t in r["trials"] if t["outcome"] == "closed")
    direct = {r["id"] for r in rows if r["trials"][0]["outcome"] == "closed"}
    oracle = {r["id"] for r in rows if any(t["outcome"] == "closed" for t in r["trials"])}
    if any(r["trials"][0]["prefix"] != "skip" or r["trials"][0]["outcome"] == "rejected" for r in rows):
        raise ValueError("invalid direct baseline")
    return dict(goals=len(rows), trials=sum(len(r["trials"]) for r in rows), direct=len(direct),
                oracle=len(oracle), rescue_ids=sorted(oracle-direct), winning_prefixes=dict(winners))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("mathlib", "choices", "out"):
        p.add_argument("--" + name, type=Path, required=True)
    p.add_argument("--lean", required=True)
    a = p.parse_args()
    rows = json.loads(a.choices.read_text())
    FILES.update(NEW)
    families = list(dict.fromkeys(r["family"] for r in rows))
    checked = []
    with ThreadPoolExecutor(2) as ex:
        work = [ex.submit(run_family, a, f, [r for r in rows if r["family"] == f]) for f in families]
        for task in work:
            result = task.result()
            checked.extend(result)
            print(result[0]["family"], len(result), flush=True)
    summary = metrics(checked) | dict(by_family={f: metrics([r for r in checked if r["family"]==f])
                                                for f in families})
    a.out.mkdir(parents=True, exist_ok=True)
    write(a.out / "structural.json", checked)
    write(a.out / "structural-summary.json", summary)
    print(json.dumps(summary), flush=True)


if __name__ == "__main__":
    main()

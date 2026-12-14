"""Blind elaborated-symbol retrieval and kernel-checked bridge comparison."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import hashlib
import importlib.util
import json
import math
from pathlib import Path
import re
import sys
import tempfile

from cohort import CASES

ROOT = Path(__file__).resolve().parent
ENGINE = ROOT
COHORT_PATH = ROOT / "cohort.py"
sys.path.insert(0, str(ROOT.parent / "lemma-staging"))
from bridge import bridge_script
from stage import SYMBOLIC, accepted, check, dump
from check import lean_run

IDENT = re.compile(r"[A-Za-z_]\w*(?:\.[A-Za-z_][\w!?']*)+\Z")
DROP = {"Eq", "HEq", "And", "Or", "Not", "Exists", "Iff", "True", "False",
        "Nat", "Int", "List", "Option", "Fin", "Array", "Prod", "Sum", "Bool"}
ARMS = ("none", "top_one", "lower_one", "top_three", "lower_three", "reference_one")


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def semantic(symbols):
    return {n for n in symbols if n not in DROP and not n.startswith(("inst", "OfNat."))}


def rank(entries, query):
    symbols = semantic(query["all"])
    goal = semantic(query["goal"])
    freq = Counter(n for row in entries for n in semantic(row["all"]))
    weights = {n: math.log1p(len(entries) / (1 + freq[n])) for n in symbols}

    def score(row):
        scope = semantic(row["all"])
        consequence = semantic(row["goal"])
        def total(values):
            return sum(weights[n] for n in sorted(values & symbols))
        # Reward similar conclusions most while keeping hypotheses useful
        # for forward lemmas (e.g. eliminating an Option.bind hypothesis).
        reward = 2 * total(goal & consequence) + total(scope) + 0.6 * total(consequence)
        penalty = 0.32 * len(scope - symbols)
        return reward - penalty

    return sorted(entries, key=lambda row: (-score(row), row["name"]))


def indexes(lean):
    code = (ENGINE / "Index.lean").read_text().removeprefix("import Lean\n")
    qs = []
    for i, (_, _, binders, goal, _, _) in enumerate(CASES):
        qs.append(f"def zq{i} : Prop := ∀ {binders}, {goal}")
    with tempfile.TemporaryDirectory(prefix="zr-index-") as d:
        out = Path(d) / "index.json"
        export = f"zeta_bridge_export {json.dumps(str(out))} for " + ", ".join(
            f"zq{i}" for i in range(len(qs)))
        status, log = lean_run(lean, code + "\n" + "\n".join(qs + [export]))
        if status:
            raise RuntimeError(log)
        data = json.loads(out.read_bytes())
    entries = [row for row in data["entries"] if IDENT.fullmatch(row["name"])]
    by_query = {row["name"]: row for row in data["queries"]}
    return entries, by_query


def freeze(lean, wider=False):
    with ThreadPoolExecutor(max_workers=4) as e:
        refs = list(e.map(lambda c: check(lean, c, c[-1]), CASES))
    for c, outcome in zip(CASES, refs):
        if not accepted(*outcome):
            raise RuntimeError((c[0], outcome))
    entries, queries = indexes(lean)
    names = {r["name"] for r in entries}
    rankings = []
    for i, c in enumerate(CASES):
        query = queries[f"zq{i}"]
        # Ranking consumes elaborated statement features only; no proof,
        # designated reference name, family tag, or case ID enters the ranker.
        ordered = rank(entries, query)
        if c[4] not in names:
            raise RuntimeError((c[0], "reference control not in corpus", c[4]))
        rankings.append({"id": c[0], "family": c[1], "top_six": [r["name"] for r in ordered[:6]],
                         **({"next_six": [r["name"] for r in ordered[6:12]]} if wider else {}),
                         "reference_rank": next(j for j, r in enumerate(ordered, 1) if r["name"] == c[4]),
                         "features": {"all": sorted(semantic(query["all"])),
                                      "goal": sorted(semantic(query["goal"]))}})
    dump(ROOT / ("width-rankings.json" if wider else "rankings.json"), {"declarations": len(entries), "rows": rankings,
                                  "cohort_sha256": digest(COHORT_PATH)})
    print(f"Verified {len(CASES)} reference proofs; indexed {len(entries)} core theorems.")


def local_names(binders):
    names = []
    for m in re.finditer(r"\(([\w!?']+(?: [\w!?']+)*)\s*:", binders):
        names.extend(m[1].split())
    return names[:8]


def body_for(c, lemmas):
    pieces = []
    for lemma in lemmas:
        body, _ = bridge_script(lemma, local_names(c[2]))
        # Exclude the per-candidate fallback. There is one independent
        # original-state baseline per proof trial, not one per lemma.
        attempt = "\n".join(body.splitlines()[:-1])
        pieces.append("(" + attempt.replace("\n", "\n    ") + ")")
    return "first\n  | (" + SYMBOLIC + ")" + "".join("\n  | " + p for p in pieces)


def evaluate(lean, wider=False):
    saved = json.loads((ROOT / ("width-rankings.json" if wider else "rankings.json")).read_text())
    arms_order = ("top_six", "lower_six") if wider else ARMS
    if wider:
        initial = json.loads((ROOT / "rankings.json").read_text())
        if [(r["id"], r["top_six"]) for r in saved["rows"]] != [
                (r["id"], r["top_six"]) for r in initial["rows"]]:
            raise RuntimeError("primary ranking changed")
    if saved["cohort_sha256"] != digest(COHORT_PATH):
        raise RuntimeError("cohort changed since rankings were frozen")
    by_id = {c[0]: c for c in CASES}
    tasks = []
    for row in saved["rows"]:
        c = by_id[row["id"]]
        r = row["top_six"]
        arms = ({"top_six": r, "lower_six": row["next_six"]} if wider else
                dict(zip(ARMS, ([], r[:1], r[3:4], r[:3], r[3:6], [c[4]]))))
        for arm, lemmas in arms.items():
            tasks.append((c, arm, lemmas))

    def one(task):
        c, arm, lemmas = task
        body = body_for(c, lemmas)
        status, log = check(lean, c, body)
        return {"id": c[0], "arm": arm, "lemmas": lemmas, "accepted": accepted(status, log),
                "budget_or_timeout": "maximum number of heartbeats" in log or status == -1,
                "checker_log": log}
    with ThreadPoolExecutor(max_workers=6) as pool:
        trials = list(pool.map(one, tasks))
    solves = {arm: sorted(t["id"] for t in trials if t["arm"] == arm and t["accepted"])
              for arm in arms_order}
    counts = {a: len(g) for a, g in solves.items()}
    dump(ROOT / ("width-scores.json" if wider else "scores.json"), {"solves": solves, "counts": counts, "trials": trials})
    print(counts)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean", default="lean")
    p.add_argument("--wider", action="store_true")
    p.add_argument("--cohort", type=Path, help="independent cohort.py; outputs saved beside it")
    p.add_argument("command", choices=["freeze", "evaluate"])
    a = p.parse_args()
    if a.cohort:
        COHORT_PATH = a.cohort.resolve()
        ROOT = COHORT_PATH.parent
        spec = importlib.util.spec_from_file_location("independent_bridge_cohort", COHORT_PATH)
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        CASES = module.CASES
        if len({x[0] for x in CASES}) != len(CASES):
            raise ValueError("duplicate case IDs")
    (freeze if a.command == "freeze" else evaluate)(a.lean, a.wider)

"""Budget-matched directed-first fallback on the recorded textbook cohorts."""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import time

from discovery import textbook_transfer as base
from discovery.textbook_forward_holdout import SALT

ARMS = {
    "directed": lambda row, name, budget: base.render(row, base.directed(name), heartbeats=budget),
    "forward": lambda row, name, budget: base.render_forward(row, name, heartbeats=budget),
}
HEARTBEATS_PER_ARM = base.HEARTBEATS // 2
SECONDS_PER_ARM = base.SECONDS // 2
FRESH_SALT = "zeta-textbook-fallback-fresh-v1"


def score(row, name, check, *, order=("directed", "forward")):
    """Use two equally capped processes at most; first accepted proof wins."""
    if sorted(order) != sorted(ARMS):
        raise ValueError("fallback must use each distinct strategy at most once")
    attempts = []
    deadline = time.monotonic() + base.SECONDS
    for arm in order:
        seconds = min(SECONDS_PER_ARM, deadline - time.monotonic())
        if seconds <= 0:
            break
        script = ARMS[arm](row, name, HEARTBEATS_PER_ARM)
        verdict = check(script, seconds)
        result = {"arm": arm, **verdict}
        if verdict["state"] == "proved":
            result["certificate"] = script
        attempts.append(result)
        if verdict["state"] == "proved":
            return {"state": "proved", "winner": arm, "attempts": attempts}
    return {"state": "unsolved", "winner": None, "attempts": attempts}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--proofnet", required=True, type=Path)
    p.add_argument("--lean", required=True)
    p.add_argument("--out", required=True, type=Path)
    p.add_argument("--workers", type=int, default=4)
    p.add_argument("--fresh", action="store_true", help="score the second disjoint cohort")
    a = p.parse_args()
    root = a.proofnet.resolve()
    suite = Path(__file__).resolve().parents[1] / "experiments" / "textbook-forward"
    prior_dev = json.loads((suite / "development-results.json").read_text())
    prior_holdout = json.loads((suite / "holdout-results.json").read_text())
    cases = {r["case"]: r for r in base.source(root)}
    holdout_cases = {r["case"]: r for r in base.source(root, salt=SALT, count=18)}
    work = [
        ("development", cases[x["case"]], x["hint"]["lemma"], x)
        for x in prior_dev["trials"]
    ] + [
        ("prior_holdout", holdout_cases[x["case"]], x["hint"], x)
        for x in prior_holdout["trials"]
        if x.get("hint_availability") == "elaborated"
    ]

    if a.fresh:
        hints = json.loads((suite / "fallback-fresh-hints.json").read_text())
        already_seen = cases.keys() | {x["case"] for x in prior_holdout["trials"]}
        if already_seen & hints.keys():
            raise ValueError("fresh cohort overlaps previous evaluations")
        fresh_rows = {r["case"]: r for r in base.source(root, salt=FRESH_SALT, count=20)}
        work = [("fresh", fresh_rows[k], hints[k], None) for k in sorted(hints)]

    def run(entry):
        cohort, row, name, prior = entry
        case = row["case"]

        def check(scr, sec=base.SECONDS):
            return base.check(a.lean, root, scr, True, seconds=sec)

        if prior is None:
            report = {"cohort": cohort, "case": case, "sha256": row["sha256"], "hint": name}
            report["elaboration"] = base.check(a.lean, root, base.render(row, None), False)
            if report["elaboration"]["state"] != "elaborated":
                print(cohort, case, "ineligible statement", flush=True)
                return report
            report["hint_availability"] = base.check(
                a.lean, root, row["prelude"] + f"\n#check {name}\n", False
            )["state"]
            scripts = {"ordinary": base.render(row, base.applications())}
            if report["hint_availability"] == "elaborated":
                scripts["directed"] = ARMS["directed"](row, name, base.HEARTBEATS)
            report["full_budget"] = {}
            for arm, script in scripts.items():
                verdict = check(script)
                if verdict["state"] == "proved":
                    verdict["certificate"] = script
                report["full_budget"][arm] = verdict
            if report["hint_availability"] == "elaborated":
                report["fallback"] = score(row, name, check)
            print(cohort, case, {k: v["state"] for k, v in report["full_budget"].items()},
                  (report.get("fallback") or {}).get("state"), flush=True)
            return report

        if "sha256" in prior and prior["sha256"] != row["sha256"]:
            raise ValueError(f"source drift: {case}")
        result = score(row, name, check)
        print(cohort, case, result["state"], result["winner"], flush=True)
        return {
            "cohort": cohort, "case": case, "sha256": row["sha256"],
            "hint": name, "fallback": result,
            "full_budget_directed": prior["arms"]["directed"]["state"],
            "full_budget_forward": prior["arms"]["forward"]["state"],
        }

    with ThreadPoolExecutor(a.workers) as pool:
        trials = list(pool.map(run, work))
    a.out.parent.mkdir(parents=True, exist_ok=True)
    base.dump(a.out, {"source_revision": base.REV, "heartbeats_per_arm": HEARTBEATS_PER_ARM,
                      "seconds_per_arm": SECONDS_PER_ARM, "trials": trials})


if __name__ == "__main__":
    main()

"""Post hoc executable prototype: typed hint to bounded, checked Lean action."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import re

from stage import CASES, ROOT, SYMBOLIC, accepted, check, dump

STRATEGIES = ("apply {lemma}", "rw [{lemma}]", "simp only [{lemma}]",
              "apply {lemma}.mp", "apply {lemma}.mpr")
LOCAL_STRATEGIES = ("have zetaBridge := {lemma} {local}",
                    "have zetaBridge := {lemma}.mp {local}",
                    "have zetaBridge := {lemma}.mpr {local}")


def bridge_script(lemma, names):
    if not names or len(names) <= 8:
        locals_ = names
    else:
        locals_ = names[:8]
    steps = [s.format(lemma=lemma) for s in STRATEGIES]
    steps += [s.format(lemma=lemma, local=local) for local in locals_ for s in LOCAL_STRATEGIES]
    # Each branch must close all goals. No original theorem is available
    # in the environment and no hand-staged action is part of this search.
    branches = ["(" + st + " <;> (" + SYMBOLIC + ") <;> done)" for st in steps]
    return "first\n" + "\n".join("  | " + b for b in branches + ["(" + SYMBOLIC + ")"]), len(steps)


def run(lean):
    initial_prompts = {r["id"]: r["prompt"] for r in
                       json.loads((ROOT.parent / "lemma-oracle" / "prompts.json").read_text())
                       if r["arm"] == "none"}

    def one(c):
        id_, _, _, _, useful, related, *_ = c
        state = initial_prompts[id_].split("⊢", 1)[0].splitlines()[1:]
        names = []
        for line in state:
            label = re.match(r"^([\w'!?]+(?: [\w'!?]+)*)\s+:", line)
            if label:
                names.extend(label[1].split())
        rows = {}
        for arm, lemma in [("none", None), ("related", related), ("useful", useful)]:
            script, count = bridge_script(lemma, names) if lemma else (SYMBOLIC, 0)
            status, log = check(lean, c, script)
            rows[arm] = {"accepted": accepted(status, log), "branches": count,
                         "checker_log": log, "script": script}
        return {"id": id_, **rows}

    with ThreadPoolExecutor(max_workers=3) as executor:
        rows = list(executor.map(one, CASES))
    dump(ROOT / "bridge.json", {"rows": rows})
    print({a: sum(r[a]["accepted"] for r in rows) for a in ("none", "related", "useful")})


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean", default="lean")
    run(p.parse_args().lean)

"""Equal total solver budgets for audited root replay versus native Lean."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import subprocess
import time

from . import textbook_depth as depth
from . import textbook_prospective as source
from . import textbook_transfer as tb

IDS = (217, 50, 36, 60, 222, 242, 213, 234, 38, 246, 245, 224)
NATIVE = ("intros\naesop", "intros\nexact?",
          "intros\nfirst | (simp_all; grind; done) | (solve_by_elim; done)")
PRIOR = "0583ab55a2ee5d72aae6f3c858edeea4804a452e"
MAX_SLOTS = 4
ARMS = ("native", "replay")
SENTINEL = "\n#check zr_nonexistent_exploratory_sentinel\n"


def get_rows(root):
    source.EXTRA_REFS = (*source.EXTRA_REFS, depth.PRIOR, PRIOR)
    source.FAMILIES, source.COUNT = ("Dummit", "Herstein"), 1000
    eligible = {r["case"]: r for r in source.cohort(root)}
    return [eligible[f"proofnet-{i}"] for i in IDS]


def results(lean, root, row):
    def run(tactic, diagnostic=False):
        start = time.monotonic()
        script = tb.render(row, tactic)
        x = tb.check(lean, root, script + (SENTINEL if diagnostic else ""), True)
        if any("unexpected token" in m or "unknown tactic" in m.lower() for level,m in x.get("messages",()) if level=="error"):
            raise RuntimeError(f"tactic harness syntax error {row['case']}: {x}")
        x["wall_seconds"] = round(time.monotonic() - start, 4)
        if diagnostic:
            x["proposals"] = depth.proposals(x)
        x.pop("messages", None)
        if x["state"] == "proved":
            if diagnostic:
                raise RuntimeError("an exploratory scout must never be accepted")
            check = tb.check(lean, root, script, True)
            if check["state"] != "proved" or check["axioms"] != x["axioms"]:
                raise RuntimeError("independent proof replay disagreed")
            x.update(tactic=tactic, script_sha256=tb.digest(script.encode()), independent_replay="proved")
        return x

    e = tb.check(lean, root, tb.render(row, None), False)
    if e["state"] != "elaborated":
        errors = [m[:160] for level,m in e.get("messages",()) if level == "error"]
        return dict(case=row["case"], elaboration=e["state"], first_error=errors[:1], arms={})
    common = run(depth.SHARED)
    order = ARMS if int(row["src_sha256"][0], 16) % 2 == 0 else ARMS[::-1]
    arms = {}
    if common["state"] != "proved":
        for arm in order:
            slots = []
            if arm == "native":
                for tactic in NATIVE:
                    slots.append(run(tactic))
                    if slots[-1]["state"] == "proved":
                        break
            else:
                slots.append(run(depth.EXPLORE, diagnostic=True))
                names = slots[-1]["proposals"]
                constructors = [depth.final_tactic(names, width=True)]
                constructors.append("first | (intros; aesop; done)" +
                    "".join(f" | (intros; first | (rw [{name}] <;> {depth.LEAF}; done) | (rw [← {name}] <;> {depth.LEAF}; done))"
                            for name in names))
                for tactic in constructors:
                    slots.append(run(tactic))
                    if slots[-1]["state"] == "proved":
                        break
            if len(slots) > MAX_SLOTS - 1:
                raise RuntimeError("attempt cap violated")
            arms[arm] = slots
    return dict(case=row["case"], elaboration="elaborated", common=common, order=order, arms=arms)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for field in ("proofnet", "manifest"):
        p.add_argument("--"+field, required=True, type=Path)
    p.add_argument("--lean")
    p.add_argument("--out", type=Path)
    a = p.parse_args()
    root = a.proofnet.resolve()
    rows = get_rows(root)
    m = dict(revision=tb.REV, ids=[{k:r[k] for k in ("case","family","name","src_sha256")} for r in rows],
             slot_heartbeats=tb.HEARTBEATS, slot_wall_seconds=tb.SECONDS, slots=MAX_SLOTS)
    if a.out is None:
        if a.manifest.exists():
            raise FileExistsError(a.manifest)
        tb.dump(a.manifest, m)
        return
    if json.loads(a.manifest.read_text()) != m:
        raise ValueError("manifest drift")
    for command, pin in [([a.lean,"--version"],"version 4.34.0"),
                          (["git","-C",str(root/".lake/packages/mathlib"),"rev-parse","HEAD"],source.MATHLIB)]:
        if pin not in subprocess.check_output(command, text=True):
            raise RuntimeError("toolchain drift")
    for stmt,tactic,expected in ((": True","trivial","proved"),(": False","sorry","audit_rejected")):
        if tb.check(a.lean,root,tb.render(dict(prelude="",statement=stmt),tactic),True)["state"] != expected:
            raise RuntimeError("audit canary failed")
    receipt = dict(manifest_sha256=tb.digest(a.manifest.read_bytes()),
                   runner_sha256=tb.digest(Path(__file__).read_bytes()), rows=[])
    if a.out.exists():
        existing = json.loads(a.out.read_text())
        if any(existing[k]!=receipt[k] for k in ("manifest_sha256","runner_sha256")):
            raise RuntimeError("receipt drift")
        if [r["case"] for r in existing["rows"]] != [r["case"] for r in rows[:len(existing["rows"])]]:
            raise RuntimeError("receipt prefix drift")
        receipt = existing
    with ThreadPoolExecutor(max_workers=2) as pool:
        for r in pool.map(lambda row: results(a.lean, root, row), rows[len(receipt["rows"]):]):
            receipt["rows"].append(r)
            temporary = a.out.with_suffix(".partial")
            tb.dump(temporary,receipt)
            temporary.replace(a.out)
            print(r["case"], r["elaboration"], (r.get("common") or {}).get("state"),
                  {k:[v["state"] for v in slots] for k,slots in r["arms"].items()},flush=True)


if __name__ == "__main__":
    main()


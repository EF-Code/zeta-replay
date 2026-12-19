"""Independent frozen test: structural decomposition versus unchanged native search."""
import argparse
import json
from pathlib import Path
import subprocess
from concurrent.futures import ThreadPoolExecutor
from . import textbook_depth as depth
from . import textbook_prospective as source
from . import textbook_transfer as tb

IDS = ("proofnet-158", "proofnet-338", "proofnet-351", "proofnet-357", "proofnet-85")
FINISH = "(first | (simp_all; done) | (grind; done) | (exact? +grind; done) | (solve_by_elim; done))"
SPLIT = "\n".join((
    "first",
    f"  | (intros; {FINISH}; done)",
    f"  | (intros; constructor <;> {FINISH}; done)",
    f"  | (intros; constructor <;> (try constructor) <;> {FINISH}; done)",
    f"  | (intros; ext <;> {FINISH}; done)",
))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--proofnet", required=True, type=Path)
    p.add_argument("--manifest", required=True, type=Path)
    p.add_argument("--lean")
    p.add_argument("--out", type=Path)
    a = p.parse_args()
    root = a.proofnet.resolve()
    previous = {r["case"] for r in depth.cohort(root)}
    source.EXTRA_REFS = (*source.EXTRA_REFS, depth.PRIOR)
    source.FAMILIES = ("Rudin", "Herstein")
    source.COUNT = 1000
    lookup = {r["case"]:r for r in source.cohort(root)}
    if not set(IDS) <= lookup.keys() or set(IDS) & previous:
        raise ValueError("independent source lock drift")
    rows = [lookup[k] for k in IDS]
    manifest = dict(source=tb.REV, rows=[{k:r[k] for k in ("case","name","family","src_sha256")} for r in rows])
    if not a.out:
        if a.manifest.exists():
            raise FileExistsError(a.manifest)
        tb.dump(a.manifest, manifest)
        return
    if json.loads(a.manifest.read_text()) != manifest:
        raise ValueError("manifest drift")
    for cmd, needle in [([a.lean,"--version"], "version 4.34.0"),
                          (["git","-C",str(root/".lake/packages/mathlib"),"rev-parse","HEAD"],source.MATHLIB)]:
        if needle not in subprocess.check_output(cmd,text=True):
            raise ValueError("toolchain drift")
    for stmt, tactic, expected in [(": True","trivial","proved"),(": False","sorry","audit_rejected")]:
        if tb.check(a.lean,root,tb.render(dict(prelude="",statement=stmt),tactic),True)["state"] != expected:
            raise RuntimeError("kernel audit canary failed")
    def trial(r):
        ell = tb.check(a.lean,root,tb.render(r,None),False)
        if ell["state"] != "elaborated":
            return dict(case=r["case"],elaboration=ell,arms={})
        tactics = dict(ordinary=depth.SHARED, decomposition=SPLIT)
        keys = tuple(tactics)
        if int(r["src_sha256"][0],16)%2: keys = keys[::-1]
        arms = {}
        for key in keys:
            script = tb.render(r,tactics[key])
            x = tb.check(a.lean,root,script,True)
            if x["state"] == "proved":
                y = tb.check(a.lean,root,script,True)
                if y["state"] != "proved" or y["axioms"] != x["axioms"]:
                    raise RuntimeError("independent replay failed")
                x.update(tactic=tactics[key],certificate_sha256=tb.digest(script.encode()),
                         independent_replay="proved")
            arms[key]=x
        return dict(case=r["case"],elaboration="elaborated",order=keys,arms=arms)
    receipts=dict(manifest_sha256=tb.digest(a.manifest.read_bytes()),rows=[])
    with ThreadPoolExecutor(max_workers=2) as pool:
        for r in pool.map(trial,rows):
            receipts["rows"].append(r)
            tb.dump(a.out,receipts)
            print(r["case"],{k:v["state"] for k,v in r["arms"].items()},flush=True)


if __name__ == "__main__":
    main()


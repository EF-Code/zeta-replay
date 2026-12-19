"""Focused instance synthesis before proof search on separate goals."""
import argparse
import json
from pathlib import Path
import subprocess
from concurrent.futures import ThreadPoolExecutor
from . import textbook_depth as d
from . import textbook_equal as eq
from . import textbook_prospective as old
from . import textbook_transfer as tb

IDS = (219, 49, 46, 58, 40, 220, 233)
CONTROL = d.SHARED
TREATMENT = """first
  | (intros; infer_instance; done)
  | (intros; constructor <;> infer_instance; done)
  | (intros; apply_assumption; done)
  | (intros; simp_all; done)
  | (intros; grind; done)
  | (intros; exact? +grind; done)
  | (intros; solve_by_elim; done)"""


def main():
    p=argparse.ArgumentParser(description=__doc__)
    for f in ("proofnet","manifest"):
        p.add_argument("--"+f,required=True,type=Path)
    p.add_argument("--lean")
    p.add_argument("--out",type=Path)
    a=p.parse_args()
    root=a.proofnet.resolve()
    old.EXTRA_REFS=(*old.EXTRA_REFS,d.PRIOR,eq.PRIOR,"0ce6192fe66acb0aee408c9783702731fa3cf990")
    old.FAMILIES,old.COUNT=("Dummit","Herstein"),1000
    eligible={r["case"]:r for r in old.cohort(root)}
    rows=[eligible[f"proofnet-{i}"] for i in IDS]
    m=dict(revision=tb.REV, rows=[{k:r[k] for k in ("case","name","family","src_sha256")} for r in rows])
    if not a.out:
        if a.manifest.exists():
            raise FileExistsError(a.manifest)
        tb.dump(a.manifest,m)
        return
    if json.loads(a.manifest.read_text()) != m:
        raise ValueError("manifest drift")
    for cmd,pin in [([a.lean,"--version"],"version 4.34.0"),
                    (["git","-C",str(root/".lake/packages/mathlib"),"rev-parse","HEAD"],old.MATHLIB)]:
        if pin not in subprocess.check_output(cmd,text=True):
            raise RuntimeError("toolchain drift")
    for stmt,tactic,expected in ((": True","trivial","proved"),(": False","sorry","audit_rejected")):
        if tb.check(a.lean,root,tb.render(dict(prelude="",statement=stmt),tactic),True)["state"]!=expected:
            raise RuntimeError("kernel canary")
    def trial(r):
        ell=tb.check(a.lean,root,tb.render(r,None),False)
        if ell["state"]!="elaborated":
            return dict(case=r["case"],elaboration=ell["state"],arms={})
        arms={}
        tactics={"ordinary":CONTROL,"focused":TREATMENT}
        order=tuple(tactics)
        if int(r["src_sha256"][0],16)%2: order=order[::-1]
        for k in order:
            script=tb.render(r,tactics[k])
            v=tb.check(a.lean,root,script,True)
            if any("unexpected token" in msg or "unknown tactic" in msg.lower() for sev,msg in v.get("messages",()) if sev=="error"):
                raise RuntimeError(f"harness error {v}")
            v.pop("messages",None)
            if v["state"]=="proved":
                w=tb.check(a.lean,root,script,True)
                if w["state"]!="proved" or w["axioms"]!=v["axioms"]:
                    v.update(state="verification_disagreed", first_attempt_state="proved",
                             script_sha256=tb.digest(script.encode()),
                             independent_replay=w["state"], replay_axioms=w.get("axioms"),
                             replay_errors=[(level,msg[:300]) for level,msg in w.get("messages",())
                                            if level in ("error","process")])
                else:
                    v.update(tactic=tactics[k],script_sha256=tb.digest(script.encode()),independent_replay="proved")
            arms[k]=v
        return dict(case=r["case"],elaboration="elaborated",order=order,arms=arms)
    results=dict(manifest_sha256=tb.digest(a.manifest.read_bytes()),rows=[])
    with ThreadPoolExecutor(max_workers=1) as pool:
        for item in pool.map(trial,rows):
            results["rows"].append(item)
            tb.dump(a.out,results)
            print(item["case"],{k:v["state"] for k,v in item["arms"].items()},flush=True)


if __name__=="__main__":
    main()


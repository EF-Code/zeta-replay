"""Freeze independent authored Lean goal families and pre-grade all choices.
The evaluator only executes trusted, predeclared tactics with Lean locally.
"""
from __future__ import annotations
import argparse, concurrent.futures, hashlib, json, math, os, subprocess
from pathlib import Path
from collections import Counter
from .tasks import Task, verify, sha, valid_action

FAMILY_IMPORTS={
    "logic":"Mathlib.Data.Set.Basic",
    "sets":"Mathlib.Data.Set.Basic",
    "lists":"Mathlib.Data.List.Basic",
    "group":"Mathlib.Algebra.Group.Basic",
}

def task_specs(path):
    data=json.loads(path.read_text())
    if len(data)!=24 or len({x["name"] for x in data})!=24: raise ValueError("expected 24 distinct tasks")
    if Counter(x["family"] for x in data)!=Counter({k:6 for k in FAMILY_IMPORTS}):raise ValueError("expected six tasks/family")
    return data

def task_for(spec):
    prefix=f'import {FAMILY_IMPORTS[spec["family"]]}\nnamespace ZrHeldout\n'
    header=f'theorem {spec["name"]} {spec["statement"]} := by\n'
    oracle=tuple(s[0] for s in spec["menus"])
    if not all(len(m)==4 and len(set(m))==4 and all(valid_action(a,spec["name"]) for a in m) for m in spec["menus"]):
        raise ValueError("invalid curated option "+spec["name"])
    return Task(spec["name"],"ZrHeldout."+spec["name"],"authored diagnostic","v1",str(spec["family"]),sha(prefix+header),prefix,header,"end ZrHeldout\n",oracle,"heldout-"+spec["family"])

def build(specs,cmd,cwd,env,workers):
    def one(spec):
        task=task_for(spec);prefix=();states=[]
        state=verify(task,prefix,cmd,cwd,env=env)
        if state["status"]!="open":raise RuntimeError(f"bad initial {task.name}: {state}")
        for i,menu in enumerate(spec["menus"]):
            choices=[]
            for j,action in enumerate(menu):
                result=verify(task,prefix+(action,),cmd,cwd,env=env)
                if result["reward"] is None:raise RuntimeError(f"infrastructure {task.name}/{i}/{j} {result}")
                if j==0:
                    canon=result
                    expected="solved" if i==len(spec["menus"])-1 else "open"
                    if result["status"]!=expected:raise RuntimeError(f"oracle {task.name}/{i}: expected {expected}: {result}")
                edge="solved" if result["reward"]==1 else "next" if j==0 and result["status"]=="open" else "uncovered" if result["status"]=="open" else "rejected"
                choices.append({"action":action,"edge":edge,"status":result["status"],"reward":result["reward"]})
            states.append({"goals":state["goals"],"options":choices})
            state=canon;prefix+=(menu[0],)
        assert state["reward"]==1
        return {"name":task.name,"group":task.group,"statement":spec["statement"],"states":states}
    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:
        rows=list(pool.map(one,specs))
    return {"schema":"zeta-heldout-finite-v1","scope":"authored held-out diagnostic; not proof generation, no training on these tasks","episodes":rows,
            "counts":dict(Counter(o["edge"] for e in rows for s in e["states"] for o in s["options"]))}

def main():
    p=argparse.ArgumentParser();p.add_argument("--spec",type=Path,required=True);p.add_argument("--root",type=Path,required=True);p.add_argument("--lean",type=Path,required=True);p.add_argument("--output",type=Path,required=True);p.add_argument("--workers",type=int,default=4);a=p.parse_args()
    root=a.root.resolve();lean=a.lean.resolve()
    # Only pinned dependency packages are on LEAN_PATH, not the original RH modules.
    pkgs=("Cli","batteries","Qq","aesop","proofwidgets","importGraph","LeanSearchClient","plausible","mathlib")
    env={"PATH":str(lean.parent)+":/usr/bin:/bin","HOME":"/tmp","LEAN_PATH":os.pathsep.join(str(root/".lake/packages"/p/".lake/build/lib/lean") for p in pkgs),"LC_ALL":"C.UTF-8"}
    specs=task_specs(a.spec)
    table=build(specs,[str(lean),"-DautoImplicit=false","-DmaxHeartbeats=300000"],root,env,a.workers)
    table["spec_sha256"]=sha(a.spec.read_bytes())
    table["mathlib_rev"]=subprocess.check_output(["git","rev-parse","HEAD"],cwd=root/".lake/packages/mathlib",text=True).strip()
    table["lean_version"]=subprocess.check_output([str(lean),"--version"],text=True).strip()
    a.output.write_text(json.dumps(table,ensure_ascii=False,indent=2)+"\n")
    print(json.dumps({"episodes":len(table["episodes"]),"states":sum(len(e["states"]) for e in table["episodes"]),"counts":table["counts"],"spec_sha256":table["spec_sha256"]},indent=2))
if __name__=="__main__":main()

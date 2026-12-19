"""Run the disjoint, frozen equal-wall ordering pilot without oracle premises."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time
from . import profile_transport_order as profile
from . import scan_transport_statement_only as scan
from . import textbook_transfer as tb
from . import transport_replay as replay

ROOT=Path(__file__).resolve().parents[1]


def main():
    p=argparse.ArgumentParser(description=__doc__)
    for k in ("mathlib","manifest","out"):
        p.add_argument("--"+k,required=True,type=Path)
    p.add_argument("--lean",required=True)
    a=p.parse_args()
    root=a.mathlib.resolve()
    lean=replay.compiler(a.lean)
    m=json.loads(a.manifest.read_text())
    previous_wide=json.loads((ROOT/"experiments/textbook-auto-wide/manifest.json").read_text())
    previous_blind=json.loads((ROOT/"experiments/textbook-auto-statement-only/manifest.json").read_text())
    excludes=[r["source"] for r in previous_wide["selected"]+previous_blind["selected"]]
    scan.SALT=m["salt"]
    pinned=scan.inventory(root,m["available_modules"],excludes)
    if pinned["selected"]!=m["selected"] or len(pinned["selected"])!=6:
        raise RuntimeError("independent case lock drift")
    if not all(r["source"] not in excludes for r in m["selected"]):
        raise RuntimeError("overlapping source module")
    seed_plan=json.loads((ROOT/"experiments/textbook-transport-timing/manifest.json").read_text())
    seeds=seed_plan["repeat_seeds"]
    if (m["per_slot_heartbeats"],m["per_slot_wall_seconds"],m["repeats"])!=(tb.HEARTBEATS,tb.SECONDS,len(seeds)):
        raise RuntimeError("matched budget drift")
    receipt=dict(manifest_sha256=tb.digest(a.manifest.read_bytes()), arms=profile.ORDERINGS,
                 selector_sha256=tb.digest(replay.MODULE.read_bytes()),repeats=[])
    def order(seed,*labels):
        return hashlib.sha256(":".join((seed,*labels)).encode()).hexdigest()
    with tempfile.TemporaryDirectory() as work:
        replay.build(lean,Path(work))
        os.environ["LEAN_PATH"]=work+os.pathsep+os.environ.get("LEAN_PATH","")
        for stmt,tactic,state in ((": True","trivial","proved"),(": False","sorry","audit_rejected")):
            if tb.check(lean,root,tb.render(dict(prelude="",statement=stmt),tactic),True)["state"]!=state:
                raise RuntimeError("axiom canary failed")
        specs={}
        for case in m["selected"]:
            row=replay.replay_spec(case,False)
            e=tb.check(lean,root,tb.render(row,None),False)
            specs[case["id"]]=(row,e)
        for seed in seeds:
            rep=dict(seed=seed,rows=[])
            for case in sorted(m["selected"],key=lambda r:order(seed,r["id"],"case")):
                key=case["id"]
                row,e=specs[key]
                pair=dict(id=key,elaboration=e["state"],arms={})
                if e["state"]=="elaborated":
                    arm_order=sorted(profile.ORDERINGS,key=lambda arm:order(seed,key,arm))
                    pair["order"]=arm_order
                    scripts={}
                    for arm in arm_order:
                        tactic=profile.ORDERINGS[arm]
                        src=tb.render(row,tactic).replace(f"theorem {tb.ID} ",f"noncomputable def {tb.ID} ",1)
                        scripts[arm]=src
                        t=time.monotonic()
                        x=tb.check(lean,root,src,True)
                        pair["arms"][arm]=d=dict(state=x["state"],wall_seconds=round(time.monotonic()-t,5),
                                                script_sha256=tb.digest(src.encode()))
                        if x["state"]=="proved":
                            d["axioms"]=x["axioms"]
                    for arm,d in pair["arms"].items():
                        if d["state"]=="proved":
                            again=tb.check(lean,root,scripts[arm],True)
                            d["independent_replay"]=again["state"]
                            if again["state"]!="proved" or again.get("axioms")!=d["axioms"]:
                                d["state"]="verification_disagreed"
                else:
                    pair["errors"]=[s[:240] for l,s in e.get("messages",()) if l in ("error","process")][:2]
                rep["rows"].append(pair)
                part=a.out.with_suffix(".partial")
                tb.dump(part,{**receipt,"repeats":[*receipt["repeats"],rep]})
                part.replace(a.out)
                print(seed,key,pair["elaboration"],{k:v["state"] for k,v in pair["arms"].items()},flush=True)
            receipt["repeats"].append(rep)


if __name__=="__main__":
    main()

"""Timing-only matched profile of reorderings on fixed, already-scored goals."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time

from . import transport_replay as replay
from . import textbook_auto_wide as wide
from . import textbook_transfer as tb

NATIVE_PREFIX = "intros\nfirst\n"
if not replay.NATIVE.startswith(NATIVE_PREFIX):
    raise RuntimeError("fixed native tactic shape changed")
ORDERINGS = {
    "native_first": replay.TACTICS["automatic"],
    "transport_first": NATIVE_PREFIX + "  | zr_auto_transport\n" + replay.NATIVE[len(NATIVE_PREFIX):],
}


def main():
    p=argparse.ArgumentParser(description=__doc__)
    for name in ("mathlib","manifest","out"):
        p.add_argument("--"+name,required=True,type=Path)
    p.add_argument("--lean",required=True)
    a=p.parse_args()
    lean=replay.compiler(a.lean)
    root=a.mathlib.resolve()
    if subprocess.check_output(["git","-C",str(root),"rev-parse","HEAD"],text=True).strip()!=replay.MATHLIB:
        raise RuntimeError("Mathlib pin drift")
    manifest=json.loads(a.manifest.read_text())
    source=replay.BENCH/"results.json"
    raw=source.read_bytes()
    source_results=json.loads(raw)
    catalog=json.loads((replay.BENCH/"manifest.json").read_text())
    if (tb.digest(raw)!=manifest["source_results_sha256"]
        or tb.digest(replay.MODULE.read_bytes())!=source_results["selector_sha256"]
        or [tb.HEARTBEATS,tb.SECONDS]!=[manifest["max_heartbeats"],manifest["wall_cap_seconds"]]
        or manifest["workers"]!=1
        or list(ORDERINGS)!=manifest["policies"]):
        raise RuntimeError("receipt, selector, or resource drift")
    observed={r["id"]:r for r in source_results["rows"]}
    targets=[(r,False) for r in catalog["selected"]]+[(r,True) for r in wide.CONTROLS]
    receipt=dict(manifest_sha256=tb.digest(a.manifest.read_bytes()),source_results_sha256=tb.digest(raw),
                 policies=ORDERINGS,repeats=[],scope="timing-only on previously scored goals")
    def order_for(seed, name, salt):
        return hashlib.sha256(f"{seed}:{name}:{salt}".encode()).hexdigest()
    with tempfile.TemporaryDirectory() as work:
        rep_dir=Path(work)
        replay.build(lean,rep_dir)
        os.environ["LEAN_PATH"]=work+os.pathsep+os.environ.get("LEAN_PATH","")
        for stmt,tactic,expected in ((": True","trivial","proved"),(": False","sorry","audit_rejected")):
            if tb.check(lean,root,tb.render(dict(prelude="",statement=stmt),tactic),True)["state"]!=expected:
                raise RuntimeError("axiom canary")
        specs={}
        for row,guard in targets:
            key=row["id"]
            if not guard and tb.digest((root/row["source"]).read_bytes())!=observed[key]["source_sha256"]:
                raise ValueError("source file drift: "+key)
            spec=replay.replay_spec(row,guard)
            ell=tb.check(lean,root,tb.render(spec,None),False)
            if ell["state"]!="elaborated":
                raise RuntimeError(f"fixed benchmark source no longer elaborates: {key} {ell['state']}")
            specs[key]=spec
        for seed in manifest["repeat_seeds"]:
            repeat=dict(seed=seed,rows=[])
            cases=sorted(targets,key=lambda r:order_for(seed,r[0]["id"],"case"))
            for row,guard in cases:
                key=row["id"]
                order=sorted(ORDERINGS,key=lambda arm:order_for(seed,key,arm))
                records={}
                scripts={}
                for arm in order:
                    src=tb.render(specs[key],ORDERINGS[arm]).replace(
                        f"theorem {tb.ID} ",f"noncomputable def {tb.ID} ",1)
                    scripts[arm]=src
                    start=time.monotonic()
                    v=tb.check(lean,root,src,True)
                    rec=dict(state=v["state"],wall_seconds=round(time.monotonic()-start,5),
                             script_sha256=tb.digest(src.encode()))
                    if v["state"]=="proved":
                        rec["axioms"]=v["axioms"]
                    else:
                        rec["first_error"]=[s[:180] for l,s in v.get("messages",()) if l in ("error","process")][:1]
                    records[arm]=rec
                # Verify after both timed attempts, so verification warmup does
                # not break within-pair order alongside the first timed arm.
                for arm, data in records.items():
                    if data["state"]=="proved":
                        w=tb.check(lean,root,scripts[arm],True)
                        data["independent_replay"]=w["state"]
                        if w["state"]!="proved" or w.get("axioms")!=data["axioms"]:
                            data.update(state="verification_disagreed",replay_axioms=w.get("axioms"))
                repeat["rows"].append(dict(id=key,guard=guard,order=order,arms=records))
                print(seed,key,[(k,v["state"],v["wall_seconds"]) for k,v in records.items()],flush=True)
                interim={**receipt,"repeats":[*receipt["repeats"],repeat]}
                temp=a.out.with_suffix(".partial")
                tb.dump(temp,interim)
                temp.replace(a.out)
            receipt["repeats"].append(repeat)


if __name__=="__main__":
    main()

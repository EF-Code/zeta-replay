"""Frozen equal-budget automatic transport versus the same native portfolio."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time

from . import textbook_transfer as tb

NATIVE = """first
  | (simp_all; done)
  | (grind; done)
  | (infer_instance; done)
  | (solve_by_elim; done)"""
AUTO = NATIVE + "\n  | zr_auto_transport"
TACTICS = {"native": NATIVE, "automatic": AUTO}


def render(row, tactic):
    source = tb.render(row, tactic)
    # A class witness such as Fintype lives in Type, not Prop; still audit
    # its checked declaration using the identical #print axioms boundary.
    if tactic is not None and row["statement"].split(" : ")[-1].startswith("Fintype "):
        source = source.replace(f"theorem {tb.ID} ", f"noncomputable def {tb.ID} ", 1)
    return source


def main():
    p=argparse.ArgumentParser(description=__doc__)
    for k in ("mathlib","manifest","out"):
        p.add_argument("--"+k,required=True,type=Path)
    p.add_argument("--lean",required=True)
    a=p.parse_args()
    root=a.mathlib.resolve()
    m=json.loads(a.manifest.read_text())
    for cmd, needle in [([a.lean,"--version"],f'version {m["lean"]}'),
                         (["git","-C",str(root),"rev-parse","HEAD"],m["mathlib_revision"])]:
        if needle not in subprocess.check_output(cmd,text=True):
            raise ValueError("pin drift")
    if (m["per_slot_heartbeats"],m["per_slot_wall_seconds"],m["per_arm_slots"])!=(tb.HEARTBEATS,tb.SECONDS,1):
        raise ValueError("budget drift")
    lean_src=Path(__file__).resolve().parents[1]/"lean"/"ZrTransportAuto.lean"
    committed=subprocess.check_output(["git","show",f'{m["algorithm_commit"]}:lean/ZrTransportAuto.lean'])
    if committed!=lean_src.read_bytes():
        raise ValueError("automatic tactic drift")
    previous=os.environ.get("LEAN_PATH","")
    with tempfile.TemporaryDirectory() as lib:
        tmp=Path(lib)
        source=tmp/"ZrTransportAuto.lean"
        source.write_bytes(committed)
        subprocess.run([a.lean,"-o","ZrTransportAuto.olean",source.name],cwd=tmp,check=True,timeout=tb.SECONDS)
        os.environ["LEAN_PATH"]=lib+os.pathsep+previous
        prefix="import ZrTransportAuto\n"
        for stmt,tactic,expected in ((": True","trivial","proved"),(": False","sorry","audit_rejected")):
            if tb.check(a.lean,root,tb.render(dict(prelude=prefix,statement=stmt),tactic),True)["state"]!=expected:
                raise RuntimeError("kernel canary failed")
        def case(r):
            raw=(root/r["source"]).read_bytes()
            if r["anchor"] not in raw.decode():
                raise ValueError("source anchor missing")
            row=dict(prelude=prefix+f'import {r["module"]}\n'+r["prelude"],statement=r["statement"])
            e=tb.check(a.lean,root,tb.render(row,None),False)
            rec=dict(case=r["case"],partition=r["partition"],source_sha256=tb.digest(raw),elaboration=e["state"],arms={})
            if e["state"]!="elaborated":
                rec["error"]=[msg[:240] for sev,msg in e.get("messages",()) if sev=="error"][:1]
                return rec
            keys=tuple(TACTICS)
            if int(tb.digest(r["case"].encode())[:2],16)%2: keys=keys[::-1]
            rec["order"]=keys
            for k in keys:
                tactic=TACTICS[k]
                src=render(row,tactic)
                start=time.monotonic()
                v=tb.check(a.lean,root,src,True)
                state=v["state"]
                rec["arms"][k]=out=dict(state=state,search_wall_seconds=round(time.monotonic()-start,4),
                                         script_sha256=tb.digest(src.encode()))
                if state=="proved":
                    replay=tb.check(a.lean,root,src,True)
                    out.update(axioms=v["axioms"],tactic=tactic,independent_replay=replay["state"])
                    if replay["state"]!="proved" or replay.get("axioms")!=v["axioms"]:
                        out.update(state="verification_disagreed",replay_axioms=replay.get("axioms"))
                else:
                    out["first_error"]=[s[:200] for l,s in v.get("messages",()) if l=="error"][:1]
            if rec["arms"]["automatic"]["state"]=="proved" and rec["arms"]["native"]["state"]!="proved":
                # Independent diagnostics only; force retention of logged rewrite.
                diag=tb.check(a.lean,root,render(row,AUTO)+"\n#check zr_nonexistent_diagnostics_marker\n",True)
                rec["selected_trace"]=[msg for sev,msg in diag.get("messages",())
                                       if sev=="information" and msg.startswith("zr-transport selected ")]
            return rec
        receipt=dict(manifest_sha256=tb.digest(a.manifest.read_bytes()),algorithm_sha256=tb.digest(committed),rows=[])
        with ThreadPoolExecutor(max_workers=2) as pool:
            for item in pool.map(case,m["rows"]):
                receipt["rows"].append(item)
                tb.dump(a.out,receipt)
                print(item["case"],item["elaboration"],{k:v["state"] for k,v in item["arms"].items()},
                      item.get("selected_trace",[]),flush=True)


if __name__=="__main__":
    main()

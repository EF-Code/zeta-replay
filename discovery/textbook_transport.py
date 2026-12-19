"""Matched comparison of equality normalization with/without typeclass synthesis."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import time
from . import textbook_transfer as tb

ARMS = ("bare_instance", "normalize_native", "normalize_instance")
NATIVE = "first | (assumption; done) | (rfl; done) | (simp_all; done) | (solve_by_elim; done)"


def scripts(rewrite):
    return {
        "bare_instance": "infer_instance",
        "normalize_native": rewrite + "\n" + NATIVE,
        "normalize_instance": rewrite + "\nfirst | (infer_instance; done) | (" + NATIVE + ")",
    }


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for k in ("mathlib","manifest","out"):
        p.add_argument("--"+k, required=True,type=Path)
    p.add_argument("--lean",required=True)
    a=p.parse_args()
    root=a.mathlib.resolve()
    manifest=json.loads(a.manifest.read_text())
    if str(manifest["heartbeat_cap"])!=str(tb.HEARTBEATS) or manifest["wall_seconds"]!=tb.SECONDS:
        raise ValueError("budget drift")
    for c,n in [([a.lean,"--version"],f'version {manifest["lean"]}'),
                (["git","-C",str(root),"rev-parse","HEAD"],manifest["mathlib_revision"])]:
        if n not in subprocess.check_output(c,text=True):
            raise ValueError("toolchain drift")
    for stmt,tactic,state in ((": True","trivial","proved"),(": False","sorry","audit_rejected")):
        checked=tb.check(a.lean,root,tb.render(dict(prelude="",statement=stmt),tactic),True)
        if checked["state"]!=state:
            raise RuntimeError("axiom canary failed")
    def trial(spec):
        module_raw=(root/spec["source"]).read_bytes()
        if spec["anchor"] not in module_raw.decode():
            raise ValueError("lost source anchor: "+spec["case"])
        row=dict(prelude=f'import {spec["module"]}\n{spec["prelude"]}',statement=spec["stmt"])
        ell=tb.check(a.lean,root,tb.render(row,None),False)
        if any("object file" in m and "does not exist" in m for _,m in ell.get("messages",())):
            raise RuntimeError("incomplete import cache for "+spec["case"])
        order=ARMS
        shift=int(tb.digest(spec["case"].encode())[:2],16)%len(order)
        order=order[shift:]+order[:shift]
        entry=dict(case=spec["case"],partition=spec["mode"],source_file_sha256=tb.digest(module_raw),
                   elaboration=ell["state"], order=order, arms={})
        if ell["state"]!="elaborated":
            entry["first_error"]=[m[:240] for l,m in ell.get("messages",()) if l=="error"][:1]
            return entry
        tactics=scripts(spec["rewrite"])
        for k in order:
            start=time.monotonic()
            script=tb.render(row,tactics[k])
            result=tb.check(a.lean,root,script,True)
            data=dict(state=result["state"],wall_seconds=round(time.monotonic()-start,4),
                      script_sha256=tb.digest(script.encode()),tactic=tactics[k])
            if result["state"]=="proved":
                replay=tb.check(a.lean,root,script,True)
                data.update(axioms=result["axioms"],independent_replay=replay["state"])
                if replay["state"]!="proved" or replay.get("axioms")!=result["axioms"]:
                    data.update(state="verification_disagreed",replay_axioms=replay.get("axioms"),
                                replay_error=[m[:240] for l,m in replay.get("messages",()) if l=="error"][:1])
            else:
                data["first_error"]=[m[:240] for l,m in result.get("messages",()) if l=="error"][:1]
            entry["arms"][k]=data
        return entry
    receipt=dict(manifest_sha256=tb.digest(a.manifest.read_bytes()),
                 runner_sha256=tb.digest(Path(__file__).read_bytes()),rows=[])
    with ThreadPoolExecutor(max_workers=2) as pool:
        for row in pool.map(trial,manifest["rows"]):
            receipt["rows"].append(row)
            tb.dump(a.out,receipt)
            print(row["case"],row["elaboration"],{k:v["state"] for k,v in row["arms"].items()},flush=True)


if __name__=="__main__":
    main()

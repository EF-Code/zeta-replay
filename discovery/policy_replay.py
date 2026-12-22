"""Re-extract verifier-accepted state/action transitions from a proof script.

Prior published certificates are development data. Evaluation proofs remain
quarantined: a new split is needed before they become training examples.
"""
import argparse,gzip,json,os,time
from pathlib import Path
from discovery import learned_policy as lp,stateful_textbook as sc

def transitions(row,steps,lean,work,env,split):
    if not steps or any(lp.admissible(s)!=s for s in steps):raise ValueError("invalid script")
    checked=lp.audit_script(row,steps,lean,work,env)
    if not checked["accepted"]:raise ValueError("script did not independently verify")
    out=[]
    for i,step in enumerate(steps):
        p=lp.probe(row,steps[:i],[step],lean,work,env)
        if p["status"]!="observed" or len(p["rows"])!=1 or not p["rows"][0]["applied"]:raise ValueError("transition replay failed")
        after=p["rows"][0]["goals"]
        if (not after)!=(i==len(steps)-1):raise ValueError("premature or incomplete closure")
        out.append({"case":row["case"],"split":split,"index":i,"prefix":steps[:i],"before":p["before"],"action":step,"after":after,
                    "source_sha256":row.get("sha256"),"verified":True,"terminal":not after})
    return {"case":row["case"],"split":split,"steps":steps,"audit":checked,"transitions":out}

def main():
    p=argparse.ArgumentParser()
    for k in ("lean","modules","out"):p.add_argument("--"+k,type=Path,required=True)
    p.add_argument("--fresh-results",type=Path)
    p.add_argument("--conditioning",type=Path)
    a=p.parse_args();a.out=a.out.resolve();a.out.mkdir(parents=True,exist_ok=True)
    lean=str(a.lean.resolve());env=dict(os.environ);env["LEAN_PATH"]=str(a.modules.resolve())+":"+env.get("LEAN_PATH","")
    old=json.loads(gzip.decompress((sc.ROOT/"experiments/neural-textbook/results.json.gz").read_bytes()))["rows"]
    known={"proofnet-122":["exact (IsOpen.isConnected_iff_isPathConnected hU).mp hcU"],"proofnet-224":["exact normal_inf_normal H K"]}
    dev=[]
    for r in old:
        if r["case"] in known:
            rec=transitions(r,known[r["case"]],lean,a.out,env,"prior-development")
            dev.append(rec);print(r["case"],len(rec["transitions"]),flush=True)
    sc.dump(a.out/"prior-development.json",dev)
    if a.conditioning:
        control=json.loads(a.conditioning.read_text())
        records=[]
        for r in control:
            if r["arm"]!="provided-prefix" or not r["verified"]:continue
            row={"case":r["case"],"statement":r["statement"],"prelude":"import Lean"}
            records.append(transitions(row,r["winner"]["steps"],lean,a.out,env,"provided-prefix-canary"))
        sc.dump(a.out/"conditioning-replay.json",records)
    if a.fresh_results:
        fresh=json.loads(a.fresh_results.read_text())["rows"]
        quarantined=[]
        for r in fresh:
            rkeys=set()
            for arm,v in r["arms"].items():
                if not v["verified"]:continue
                seq=tuple(v["winner"]["steps"])
                if seq in rkeys:continue
                rkeys.add(seq)
                rec=transitions(r,list(seq),lean,a.out,env,"evaluation-quarantine")
                rec["source_arm"]=arm;quarantined.append(rec)
        sc.dump(a.out/"evaluation-quarantine.json",quarantined)
if __name__=="__main__":main()

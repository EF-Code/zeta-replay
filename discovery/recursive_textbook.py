"""Recursive checked proof-tree search with optional bounded subgoal recipe bank.

All results are separately replayed from generated tactic trees. Each theorem
uses an isolated local-context key space; no shared cache across test targets.
"""
import argparse,concurrent.futures,json,os,tempfile
from pathlib import Path
from discovery.stateful_textbook import run_lean,audit,plain_src,NAME,dump,sha,ROOT,lock

def render(row,names,cap,depth,bank,path):
    if not all(NAME.fullmatch(n) for n in names):raise ValueError("invalid premise")
    arr="#["+", ".join(json.dumps(n,ensure_ascii=False) for n in names)+"]"
    return ("import RecursivePlanner\n"+row["prelude"]+"\nset_option maxHeartbeats 200000\nset_option maxRecDepth 4096\n"
      +"open Lean Elab Tactic\nelab \"zr_rec_trial\" : tactic => ZetaRecursivePlanner.run "+arr+f" {cap} {depth} {bank} "+json.dumps(str(path))+"\n"
      +f"theorem zr_textbook_test {row['statement']} := by\n  zr_rec_trial\n#print axioms zr_textbook_test\n")

def attempt(row,names,cap,depth,bank,lean,work,env):
    with tempfile.TemporaryDirectory(dir=work) as t:
        path=Path(t)/"trace.json"
        rec=run_lean(lean,work,env,render(row,names,cap,depth,bank,path),timeout=45)
        trace=json.loads(path.read_text()) if path.exists() else None
        r={"proved":False,"state":rec["state"],"seconds":rec["seconds"],"trace":trace}
        if not trace or not trace["proved_candidate"] or not audit(rec):
            r["diagnostic"]=rec["output"][:1200]
            return r
        if trace["actions"]>cap or trace["peak_bank"]>bank:
            raise AssertionError("search resource cap violated")
        replayrow={**row,"prelude":"import ProofBridge\n"+row["prelude"]}
        plain=run_lean(lean,work,env,plain_src(replayrow,trace["script"]))
        r.update(proved=audit(plain),replay_seconds=plain["seconds"],axiom_report=plain["output"][-1000:])
        if not r["proved"]:r["state"]="replay_rejected"
        return r

def run(a):
    a.out.mkdir(parents=True,exist_ok=True);env=dict(os.environ)
    env["LEAN_PATH"]=str(a.modules)+":"+env.get("LEAN_PATH","")
    lean=str(a.lean.resolve())
    rows=json.loads(a.typed_results.read_text())["rows"]
    def score(r):
        names=r["typed"]
        arms={k:attempt(r,names,a.cap,a.depth,bank,lean,a.out,env) for k,bank in [("recursive",0),("hindsight_bank",8)]}
        print(r["case"], {k:(v["proved"],v["trace"] and (v["trace"]["actions"],v["trace"]["hits"],v["trace"]["harvests"])) for k,v in arms.items()},flush=True)
        return {k:r[k] for k in ("case","family","statement","prelude","sha256","typed")} | {"arms":arms}
    results=[]
    with concurrent.futures.ThreadPoolExecutor(a.workers) as ex:
        for r in ex.map(score,rows):
            results.append(r)
            dump(a.out/"recursive.json",{"cap":a.cap,"depth":a.depth,"typed_sha256":sha(a.typed_results.read_bytes()),"rows":results,"planner_sha256":sha((ROOT/"discovery/RecursivePlanner.lean").read_bytes())})
    for k in ("recursive","hindsight_bank"):print(k,sum(r["arms"][k]["proved"] for r in results),"/",len(results))

def main():
    p=argparse.ArgumentParser();p.add_argument("--lean",type=Path,required=True);p.add_argument("--modules",type=Path,required=True);p.add_argument("--typed-results",type=Path,required=True);p.add_argument("--out",type=Path,required=True);p.add_argument("--cap",type=int,default=64);p.add_argument("--depth",type=int,default=4);p.add_argument("--workers",type=int,default=4);a=p.parse_args();run(a)
if __name__=="__main__":main()

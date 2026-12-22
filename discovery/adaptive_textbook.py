"""Exploratory follow-up: query native Lean discrimination tree at each subgoal."""
import argparse,concurrent.futures,json,os,tempfile
from pathlib import Path
from discovery.recursive_textbook import render
from discovery.stateful_textbook import run_lean,audit,plain_src,dump,sha,ROOT

def attempt(row,lean,work,env,cap=64,depth=4):
    with tempfile.TemporaryDirectory(dir=work) as t:
        path=Path(t)/"trace.json"
        source=render(row,row["typed"],cap,depth,8,path).replace("import RecursivePlanner","import AdaptivePlanner").replace("ZetaRecursivePlanner.run","ZetaAdaptivePlanner.run")
        r=run_lean(lean,work,env,source,timeout=45)
        trace=json.loads(path.read_text()) if path.exists() else None
        result={"proved":False,"state":r["state"],"seconds":r["seconds"],"trace":trace}
        if trace and trace["proved_candidate"] and audit(r):
            if trace["actions"]>cap or trace["peak_bank"]>8:raise AssertionError("cap violation")
            replay=run_lean(lean,work,env,plain_src({**row,"prelude":"import AdaptivePlanner\n"+row["prelude"]},trace["script"]))
            result.update(proved=audit(replay),replay_seconds=replay["seconds"],axiom_report=replay["output"][-1000:])
        else:result["diagnostic"]=r["output"][-1200:]
        return result

def main():
    p=argparse.ArgumentParser();p.add_argument("--lean",type=Path,required=True);p.add_argument("--modules",type=Path,required=True);p.add_argument("--typed-results",type=Path,required=True);p.add_argument("--out",type=Path,required=True);p.add_argument("--workers",type=int,default=4);a=p.parse_args()
    a.out.mkdir(parents=True,exist_ok=True);env=os.environ.copy();env["LEAN_PATH"]=str(a.modules)+":"+env.get("LEAN_PATH","")
    lean=str(a.lean.resolve());rows=json.loads(a.typed_results.read_text())["rows"]
    def score(row):
        result=attempt(row,lean,a.out,env)
        print(row["case"],result["proved"],result.get("trace"),flush=True)
        return {"case":row["case"],"statement":row["statement"],"result":result}
    results=[]
    with concurrent.futures.ThreadPoolExecutor(a.workers) as ex:
        for r in ex.map(score,rows):
            results.append(r);dump(a.out/"adaptive.json",{"development_only":True,"source_sha256":sha((ROOT/"discovery/AdaptivePlanner.lean").read_bytes()),"typed_results_sha256":sha(a.typed_results.read_bytes()),"rows":results})
    print(sum(x["result"]["proved"] for x in results),"/",len(results))
if __name__=="__main__":main()

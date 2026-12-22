"""Load a persisted certificate bank in a separate process and recheck exact hits."""
import argparse,json,os
from pathlib import Path
from discovery.stateful_textbook import eligible,key,lock,plain_src,run_lean,audit,dump

def main():
    p=argparse.ArgumentParser();p.add_argument("--lean",type=Path,required=True);p.add_argument("--proofnet",type=Path,required=True);p.add_argument("--modules",type=Path,required=True);p.add_argument("--bank",type=Path,required=True);p.add_argument("--out",type=Path,required=True)
    a=p.parse_args();a.out.mkdir(exist_ok=True,parents=True)
    lean=str(a.lean.resolve());env=os.environ.copy();env["LEAN_PATH"]=str(a.modules)+":"+env.get("LEAN_PATH","")
    stored=json.loads(a.bank.read_text());current=lock(lean,a.proofnet)
    if stored["lock"]!=current:raise ValueError("proof bank environment/engine mismatch")
    rows=eligible(a.proofnet);result=[]
    for row in rows:
        k=key(row,current);entry=stored["entries"].get(k)
        if entry is None:continue
        if entry["statement"]!=row["statement"] or entry["prelude"]!=row["prelude"] or entry["source_sha256"]!=row["sha256"]:
            raise ValueError("proof bank key collision or tampering")
        rec=run_lean(lean,a.out,env,plain_src(row,entry["proof"]))
        result.append({"case":row["case"],"cohort":row["cohort"],"key":k,"proved":audit(rec),"seconds":rec["seconds"]})
        if not audit(rec):raise RuntimeError("certificate no longer verifies: "+row["case"])
    dump(a.out/"persistent-replay.json",result);print("Persistent exact hits rechecked:",len(result))
if __name__=="__main__":main()

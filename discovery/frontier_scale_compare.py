"""Paired 8B checkpoint comparison on the exact pre-frozen 4B cohort."""
from __future__ import annotations
import argparse,json,os,time
from pathlib import Path
from discovery import frontier_proof as fp, stateful_textbook as sc, neural_index as ni
MODEL="mradermacher/Goedel-Prover-V2-8B-GGUF"
BASE="Goedel-LM/Goedel-Prover-V2-8B"
REV="43fab68ec71738a75b0a84738e18b222d2d4e249"
SHA="919203ed088d6260fbbe124688ca04cb3e213cf63a9ed35346c69e4bec914c02"
def main():
    p=argparse.ArgumentParser()
    for k in ("lean","modules","llama","model","primary","out"):p.add_argument("--"+k,type=Path,required=True)
    p.add_argument("--tokens",type=int,default=640);p.add_argument("--timeout",type=int,default=110);p.add_argument("--threads",type=int,default=8)
    a=p.parse_args();a.out=a.out.resolve();a.out.mkdir(parents=True,exist_ok=True)
    if ni.hash_file(a.model)!=SHA:raise ValueError("8B model SHA mismatch")
    source=json.loads((a.primary/"results.json").read_text())
    cohort=json.loads((a.primary/"cohort.json").read_text())
    screen=json.loads((a.primary/"screen.json").read_text())
    expected=[r["case"] for r in screen if r["elaboration"]=="elaborated"]
    rows=source["rows"]
    if [r["case"] for r in rows]!=expected or source["cohort_sha256"]!=sc.sha((a.primary/"cohort.json").read_bytes()):raise ValueError("incomplete primary cohort")
    if source["config"]!={"tokens":a.tokens,"timeout":a.timeout,"threads":a.threads,"temperature":0,"seed":123}:raise ValueError("unmatched inference configuration")
    lean=str(a.lean.resolve());env=dict(os.environ);env["LEAN_PATH"]=str(a.modules.resolve())+":"+env.get("LEAN_PATH","")
    done=[]
    for old in rows:
        row={k:old[k] for k in ("case","family","statement","prelude","sha256")}
        rec=fp.generate(row,a);proof=fp.extract(rec["raw"],row);v=fp.check(row,proof,lean,a.out,env)
        done.append({**row,"generation":rec,"proof":proof,"verification":v,"primary_verified":old["verification"]["verified"]})
        sc.dump(a.out/"results.json",{"model":MODEL,"base":BASE,"revision":REV,"sha256":SHA,"runtime":fp.RUNTIME,"config":source["config"],"cohort_sha256":source["cohort_sha256"],"rows":done,"expected":expected})
        print(row["case"],v["state"],rec["status"],round(rec["seconds"],1),flush=True)
    print("RESULT",sum(r["verification"]["verified"] for r in done),"/",len(done),flush=True)
if __name__=="__main__":main()

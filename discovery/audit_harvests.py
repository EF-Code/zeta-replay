"""Independently close and kernel-check root-context subproofs from failed search."""
import argparse,json,os,re,tempfile
from pathlib import Path
from discovery.stateful_textbook import run_lean,NAME,dump,sha,ROOT,ALLOWED

def run(a):
    a.out.mkdir(exist_ok=True,parents=True);env=os.environ.copy();env["LEAN_PATH"]=str(a.modules)+":"+env.get("LEAN_PATH","")
    lean=str(a.lean.resolve());rows=json.loads(a.recursive.read_text())["rows"]
    targets=[r for r in rows if not r["arms"]["hindsight_bank"]["proved"] and (r["arms"]["hindsight_bank"]["trace"] or {}).get("harvests",0)>0]
    records=[]
    for row in targets:
        names=row["typed"];assert all(NAME.fullmatch(n) for n in names)
        arr="#["+", ".join(json.dumps(n) for n in names)+"]";dest=a.out/(row["case"]+".json")
        src=("import HarvestAudit\n"+row["prelude"]+"\nset_option maxHeartbeats 200000\nset_option maxRecDepth 4096\n"
             +"open Lean Elab Tactic\nelab \"zr_harvest_trial\" : tactic => ZetaHarvestAudit.run "
             +arr+" 64 4 8 "+json.dumps(str(dest))+"\n"
             +f"theorem zr_harvest_test {row['statement']} := by\n  zr_harvest_trial\n")
        r=run_lean(lean,a.out,env,src,timeout=45)
        if not dest.exists():data={"target_solved":False,"entries":[],"diagnostic":r["output"][:1200]}
        else:data=json.loads(dest.read_text())
        # Re-elaborate exported closed expressions as standalone declarations
        # in a separate process without the failed target or search tactic.
        for i,entry in enumerate(data["entries"]):
            if not entry["checked"]:continue
            levels=entry["levels"]
            if not all(NAME.fullmatch(v) for v in levels):
                entry["standalone"]=False;entry["reason"]="unsupported universe names";continue
            name="zr_closed_subproof"
            universes=("universe "+" ".join(levels)+"\n") if levels else ""
            script=(row["prelude"]+"\n"+universes+f"\nset_option maxHeartbeats 200000\ntheorem {name} :\n"
                    +entry["type"]+" :=\n"+entry["proof"]+f"\n#print axioms {name}\n")
            rr=run_lean(lean,a.out,env,script)
            deps=re.search(rf"'{name}' depends on axioms: \[([^\]]*)\]",rr["output"])
            valid=rr["state"]=="compiled" and not re.search(r"\bsorry(?:Ax)?\b",rr["output"]) and ((deps is not None and {x.strip() for x in deps[1].split(",") if x.strip()}<=ALLOWED) or f"'{name}' does not depend on any axioms" in rr["output"])
            entry.update(standalone=valid,certificate=script if valid else None,replay_diagnostic=rr["output"][:1000])
        records.append({"case":row["case"],"target_statement":row["statement"],"data":data})
        print(row["case"],data,flush=True)
    dump(a.out/"harvest-audit.json",{"recursive_sha256":sha(a.recursive.read_bytes()),"records":records})
if __name__=="__main__":
 p=argparse.ArgumentParser();p.add_argument("--lean",type=Path,required=True);p.add_argument("--modules",type=Path,required=True);p.add_argument("--recursive",type=Path,required=True);p.add_argument("--out",type=Path,required=True);a=p.parse_args();a.out=a.out.resolve();run(a)

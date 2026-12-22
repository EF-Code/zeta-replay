"""Local concrete tests for state-conditioned generated proofs and rejection."""
import argparse,json,os,threading
from pathlib import Path
from discovery import learned_policy as lp,stateful_textbook as sc

def main():
    p=argparse.ArgumentParser()
    for k in ("model","lean","modules","out"):p.add_argument("--"+k,type=Path,required=True)
    p.add_argument("--threads",type=int,default=2)
    a=p.parse_args();a.out=a.out.resolve();a.out.mkdir(parents=True,exist_ok=True)
    a.width=4;a.input_bytes=1152;a.cap=18;a.expansions=6;a.beams=3
    lean=str(a.lean.resolve());env=dict(os.environ);env["LEAN_PATH"]=str(a.modules.resolve())+":"+env.get("LEAN_PATH","")
    m=lp.TacticModel(a.model,"cpu",a.threads,a.beams,96)
    cases=[("implication","(P Q : Prop) : P → Q → P ∧ Q",True),
           ("symmetry","(P Q : Prop) (h : P ∧ Q) : Q ∧ P",True),
           ("false",": (0 : Nat) = 1",False)]
    results=[]
    for name,stmt,truth in cases:
        row={"case":name,"statement":stmt,"prelude":"import Lean"}
        initial=lp.probe(row,[],[],lean,a.out,env)
        assert initial["status"]=="observed"
        r=lp.search(row,initial["before"],"state_only",[],{},None,None,m,a,lean,a.out,env,threading.Lock())
        r.update(case=name,statement=stmt,known_true=truth)
        results.append(r)
        print(name,r["verified"],r["winner"] and r["winner"]["steps"],flush=True)
    assert not results[-1]["verified"],"false theorem accepted"
    sc.dump(a.out/"canaries.json",{"results":results,"cap":a.cap,"expansions":a.expansions,"model":lp.MODEL,"revision":lp.REVISION})
if __name__=="__main__":main()

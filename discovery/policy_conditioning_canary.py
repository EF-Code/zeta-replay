"""Development-only supplied prefixes and arithmetic examples.

The first two are authored, known truths; the logical continuation is not
an autonomous solve. A premise is supplied only in this separate diagnostic.
"""
import argparse,os,threading
from pathlib import Path
from types import SimpleNamespace
from discovery import learned_policy as lp,stateful_textbook as sc

def main():
    p=argparse.ArgumentParser()
    for k in ("model","lean","modules","out"):p.add_argument("--"+k,type=Path,required=True)
    a=p.parse_args();out=a.out.resolve();out.mkdir(parents=True,exist_ok=True)
    settings=SimpleNamespace(width=4,input_bytes=1152,cap=12,expansions=4,beams=3)
    lean=str(a.lean.resolve());env=dict(os.environ);env["LEAN_PATH"]=str(a.modules.resolve())+":"+env.get("LEAN_PATH","")
    m=lp.TacticModel(a.model,"cpu",2,3,96)
    cases=[("add_zero","(n : Nat) : n + 0 = n",{"name":"Nat.add_zero","context":["n : Nat"],"goal":"n + 0 = n"}),
         ("zero_add","(n : Nat) : 0 + n = n",{"name":"Nat.zero_add","context":["n : Nat"],"goal":"0 + n = n"}),
         ("and_comm","(P Q : Prop) (h : P ∧ Q) : Q ∧ P",{"name":"And.comm","context":["P Q : Prop"],"goal":"P ∧ Q ↔ Q ∧ P"})]
    records=[]
    for name,stmt,premise in cases:
        row={"case":name,"statement":stmt,"prelude":"import Lean"}
        init=lp.probe(row,[],[],lean,out,env);assert init["status"]=="observed"
        for arm in ("state_only","coarse_context"):
            r=lp.search(row,init["before"],arm,[premise["name"]],{premise["name"]:{"idx":0,"state":premise}},None,None,m,settings,lean,out,env,threading.Lock())
            r.update(case=name,arm=arm,statement=stmt,premise=premise);records.append(r)
            print(name,arm,r["verified"],r["winner"] and r["winner"]["steps"],flush=True)
    # Start after a supplied, genuinely executed prefix and ask the same frozen
    # policy to continue. Independent audit must include the supplied prefix.
    row={"case":"implication-prefix","statement":"(P Q : Prop) : P → Q → P ∧ Q","prelude":"import Lean"}
    prefix=["intro hP hQ"]
    init=lp.probe(row,prefix,[],lean,out,env);assert init["status"]=="observed"
    r=lp.search(row,init["before"],"state_only",[],{},None,None,m,settings,lean,out,env,threading.Lock(),initial_steps=prefix)
    r.update(case=row["case"],arm="provided-prefix",statement=row["statement"],supplied_prefix=prefix);records.append(r)
    print(row["case"],r["verified"],r["winner"] and r["winner"]["steps"],flush=True)
    sc.dump(out/"results.json",records)
if __name__=="__main__":main()

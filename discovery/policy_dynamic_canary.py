"""Development canary for live-state premise reranking through an actual prefix."""
import argparse,os
from pathlib import Path
from types import SimpleNamespace
from discovery import learned_policy as lp, neural_index as ni, neural_textbook as nt,stateful_textbook as sc

def main():
    p=argparse.ArgumentParser()
    for k in ("model","retriever","lean","modules","out"):p.add_argument("--"+k,type=Path,required=True)
    a=p.parse_args();out=a.out.resolve();out.mkdir(parents=True,exist_ok=True)
    env=dict(os.environ);env["LEAN_PATH"]=str(a.modules.resolve())+":"+env.get("LEAN_PATH","")
    lean=str(a.lean.resolve())
    row={"case":"dynamic-prefix","statement":"(P Q : Prop) : P → Q → P ∧ Q","prelude":"import Lean"}
    root=lp.probe(row,[],[],lean,out,env)
    steps=["intro hP hQ"]
    after=lp.probe(row,steps,[],lean,out,env)
    assert root["status"]==after["status"]=="observed"
    assert root["before"]!=after["before"]
    pool=["Nat.add_zero","And.left","And.right","And.intro","Or.inl","And.comm"]
    raw=nt.export(pool,"import Lean",lean,out,env)
    assert len(raw)==len(pool)
    states={r["name"]:{"idx":i,"state":r} for i,r in enumerate(raw)}
    enc=ni.Encoder(a.retriever,"cpu",2,16)
    vectors=enc.premises(raw)
    scores=enc.queries([root["before"][0],after["before"][0]])@vectors.T
    ranked=[]
    for s in scores:
        ranked.append([{"name":n,"score":float(s[states[n]["idx"]])} for n in sorted(pool,key=lambda n:(-float(s[states[n]["idx"]]),n))])
    m=lp.TacticModel(a.model,"cpu",2,3,96)
    config=SimpleNamespace(width=4,input_bytes=1152,cap=12,expansions=4)
    learned=lp.search(row,after["before"],"neural_context",pool,states,vectors,enc,m,config,lean,out,env,m.lock,initial_steps=steps)
    res={"case":row["case"],"statement":row["statement"],"supplied_prefix":steps,"root":root["before"],"after":after["before"],"pool":pool,"ranked_root":ranked[0],"ranked_after":ranked[1],"learned_continuation":learned}
    sc.dump(out/"results.json",res)
    print("ranked root",ranked[0],flush=True);print("ranked after",ranked[1],flush=True);print("verified",learned["verified"],learned["winner"] and learned["winner"]["steps"],flush=True)
if __name__=="__main__":main()

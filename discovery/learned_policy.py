"""Frozen-model tactic generation with a matched, Lean-checked proof search.

A candidate tactic is data, not a shell or Lean command. Only a conservative
single-tactic subset is admitted; each complete script is independently
replayed and axiom audited. Pretty states are observations, not proof keys.
"""
from __future__ import annotations
import argparse, collections, concurrent.futures, gzip, hashlib, heapq, json, math, os, re, tempfile, threading, time
from pathlib import Path
from discovery import stateful_textbook as sc, textbook_transfer as prior, typed_textbook as tt
from discovery import neural_textbook as nt, neural_index as ni

MODEL="kaiyuy/leandojo-lean4-retriever-tacgen-byt5-small"
REVISION="ecace32f4ff71b460a04888b9e9ab81a3e6db5e4"
SHA256="e7c471f38a37b27730fb665cdb1ebbf83a37572913e4186d02a85bf1924db944"
REPROVER="fd6d99c01e8bd8fd8f3fd1de4cd0bc4a7f158eaa"
SALT="zeta-learned-policy-v1"
ARM_NAMES=("state_only","coarse_context","neural_context")
ALLOWED=set("rfl exact apply refine intro intros rintro constructor left right use existsi cases rcases induction induction' rw rewrite simp simpa simp_all dsimp change unfold unfold_let delta congr ext funext have specialize obtain ring ring_nf linarith nlinarith omega norm_num positivity assumption contradiction exfalso push_neg contrapose contrapose! by_contra by_cases split split_ifs aesop grind solve_by_elim exact? apply? trivial decide decompose".split())
BLOCK=re.compile(r"\b(?:sorry|sorryAx|admit|unsafe|axiom|run_tac|elab|macro|syntax|set_option|import|native_decide|eval|compile|implemented_by|IO|System|FilePath|by|tactic|Lean)\b|[;#`\x00-\x1f]|--|/-|-/|<;>|\|>")
def admissible(text):
    s=text.replace("<a>","").replace("</a>","").strip()
    if not s or len(s.encode())>512 or BLOCK.search(s) or s.split()[0] not in ALLOWED:
        return None
    return s

def frozen(root):
    old=[]
    for folder in ("textbook-stateful","typed-textbook","neural-textbook"):
        old+=json.loads(gzip.decompress((sc.ROOT/"experiments"/folder/"cohort.json.gz").read_bytes()))
    exclude={r["case"] for r in old}
    seen={re.sub(r"\s+","",r["statement"]) for r in old}
    n=sc.COUNT
    try:
        sc.COUNT=10000; candidates=sc.eligible(root)
    finally:sc.COUNT=n
    out=[]
    for family in prior.FAMILIES:
        rows=sorted((r for r in candidates if r["cohort"]=="fresh" and r["family"]==family and r["case"] not in exclude),key=lambda r:sc.sha(SALT+":"+r["case"]))
        for r in rows:
            k=re.sub(r"\s+","",r["statement"])
            if k in seen:continue
            out.append({**r,"cohort":"policy-fresh"});seen.add(k)
            if sum(x["family"]==family for x in out)==2:break
    return out

def arr(xs):return "#["+", ".join(json.dumps(x,ensure_ascii=False) for x in xs)+"]"

def probe(row,steps,actions,lean,work,env):
    assert all(admissible(x)==x for x in actions+steps)
    with tempfile.TemporaryDirectory(dir=work) as d:
        path=Path(d)/"trace.json"
        src=("import PolicyProbe\n"+row["prelude"]+"\nset_option maxHeartbeats 200000\nset_option maxRecDepth 4096\n"
             +"open Lean Elab Tactic\nelab \"zr_policy_trial\" : tactic => ZetaPolicyProbe.run "
             +arr(steps)+" "+arr(actions)+" "+json.dumps(str(path))+"\n"
             +f"example {row['statement']} := by\n  zr_policy_trial\n")
        rec=sc.run_lean(lean,work,env,src,timeout=35)
        if not path.exists():return {"status":rec["state"],"seconds":rec["seconds"],"diagnostic":rec["output"][:1000],"rows":[]}
        data=json.loads(path.read_text())
        data.update(status="observed",seconds=rec["seconds"])
        return data

def render_premise(s):
    args=" ".join("("+c+")" for c in s["context"])
    return f"theorem <a>{s['name']}</a> {args} : {s['goal']}"

def prompt(goals,names,states,limit):
    root="\n\n".join(g["pretty"] for g in goals)
    if len(root.encode())>limit:return None,[]
    prefix="";used=[]
    # Highest-ranked premise closest to proof state, following ReProver.
    for n in names:
        if n not in states:continue
        candidate=render_premise(states[n])+"\n\n"
        if len((candidate+prefix+root).encode())>limit:continue
        prefix=candidate+prefix;used.append(n)
    return prefix+root,used

class TacticModel:
    def __init__(self,path,device,threads,beams,max_new):
        import torch
        from transformers import AutoTokenizer,AutoModelForSeq2SeqLM
        with (path/"model.safetensors").open("rb") as f:
            if hashlib.file_digest(f,"sha256").hexdigest()!=SHA256:raise ValueError("checkpoint SHA mismatch")
        torch.set_num_threads(threads)
        self.model=AutoModelForSeq2SeqLM.from_pretrained(path,local_files_only=True,use_safetensors=True,trust_remote_code=False).eval().to(device)
        self.tokenizer=AutoTokenizer.from_pretrained(path,local_files_only=True,trust_remote_code=False)
        self.torch=torch;self.device=device;self.beams=beams;self.max_new=max_new;self.lock=threading.Lock()
        self.parameters=sum(p.numel() for p in self.model.parameters())

    def generate(self,inp):
        with self.lock,self.torch.inference_mode():
            start=time.perf_counter()
            tokens=self.tokenizer(inp,return_tensors="pt").to(self.device)
            out=self.model.generate(**tokens,max_new_tokens=self.max_new,num_beams=self.beams,num_return_sequences=self.beams,length_penalty=0.0,do_sample=False,return_dict_in_generate=True,output_scores=True)
            data=[]
            for seq,raw,score in zip(out.sequences,self.tokenizer.batch_decode(out.sequences,skip_special_tokens=True),out.sequences_scores):
                ended=bool((seq==self.model.config.eos_token_id).any().item())
                cleaned=admissible(raw) if ended else None
                data.append({"raw":raw,"action":cleaned,"log_probability":float(score),"eos":ended})
            return data,time.perf_counter()-start

def audit_script(row,steps,lean,work,env):
    assert all(admissible(x)==x for x in steps)
    src=sc.prelude(row)+f"theorem zr_textbook_test {row['statement']} := by\n"+"\n".join("  "+s for s in steps)+"\n#print axioms zr_textbook_test\n"
    run=sc.run_lean(lean,work,env,src)
    return {"accepted":sc.audit(run),"seconds":run["seconds"],"report":run["output"][-1600:]}

def search(row,initial,arm,pool,states,premises,encoder,model,a,lean,work,env,lock,initial_steps=()):
    # Dijkstra-like ranking by cumulative negative model log-probability.
    # Goal count is only a tie break, not a learned proof-progress estimate.
    queued=[(0.0,len(initial),0,0,list(initial_steps),initial)]
    visited=set();trace=[];serial=0;used=0;replayed=0;generated=0;winner=None
    start=time.perf_counter()
    while queued and len(trace)<a.expansions and used<a.cap:
        cost,_,depth,_,steps,goals=heapq.heappop(queued)
        if tuple(steps) in visited:continue
        visited.add(tuple(steps))
        names=[]
        if arm=="coarse_context":names=pool[:a.width]
        elif arm=="neural_context":
            with lock:
                q=encoder.queries([goals[0]])[0]
                scores=premises@q
            names=sorted(pool,key=lambda n:(-float(scores[states[n]["idx"]]),n))[:a.width]
        inp,used_names=prompt(goals,names,{n:states[n]["state"] for n in names},a.input_bytes)
        node={"prefix":steps,"goals":goals,"prior_cost":cost,"selected_premises":names,"prompt_premises":used_names}
        if inp is None:
            node.update(status="input_too_long");trace.append(node);continue
        proposals,gen_seconds=model.generate(inp)
        generated+=len(proposals);node.update(proposals=proposals,generation_seconds=gen_seconds,input_bytes=len(inp.encode()))
        distinct={}
        for p in proposals:
            if p["action"] is not None and math.isfinite(p["log_probability"]):
                distinct.setdefault(p["action"],p["log_probability"])
        actions=list(distinct)[:a.cap-used]
        if not actions:
            node.update(status="no_admissible_proposal");trace.append(node);continue
        observed=probe(row,steps,actions,lean,work,env)
        # Count submitted actions, even if probe process failed. Replay is
        # additional work, separately reported; do not count it as new search.
        used+=len(actions);replayed+=len(steps)
        node.update(status=observed["status"],check=observed);trace.append(node)
        if observed["status"]!="observed":continue
        for result in observed["rows"]:
            if not result["applied"]:continue
            path=steps+[result["action"]]
            new=result["goals"]
            if not new:
                verify=audit_script(row,path,lean,work,env)
                result["verification"]=verify
                if verify["accepted"]:
                    winner={"steps":path,"verification":verify};break
                continue
            if new==goals: # diagnostic no-change heuristic, not state equivalence
                result["pruned"]="unchanged_observation";continue
            if depth+1<a.expansions:
                serial+=1
                heapq.heappush(queued,(cost-distinct[result["action"]],len(new),depth+1,serial,path,new))
        if winner:break
    return {"verified":winner is not None,"winner":winner,"candidate_actions":used,"replay_prefix_actions":replayed,"generated":generated,"expanded":len(trace),"seconds":time.perf_counter()-start,"trace":trace}

def prepare(a,lean,env):
    cohort=frozen(a.proofnet)
    if len(cohort)!=12:raise ValueError("expected 12 target candidates")
    sc.dump(a.out/"cohort.json",cohort)
    def check(r):
        row=sc.screen_query(r,lean,a.out,env)
        if row["elaboration"]=="elaborated":
            x=probe(row,[],[],lean,a.out,env)
            if x["status"]=="observed" and x["before"]:row["initial"]=x["before"]
            else:row.update(elaboration="probe_failed",diagnostic=x.get("diagnostic",""))
        return row
    with concurrent.futures.ThreadPoolExecutor(4) as p: screened=list(p.map(check,cohort))
    sc.dump(a.out/"screen.json",screened)
    usable=[r for r in screened if r["elaboration"]=="elaborated"]
    pools,total=tt.broad_pool(a.index,usable,a.lanes)
    sc.dump(a.out/"pools.json",{"index_count":total,"index_sha256":ni.hash_file(a.index),"pools":pools})
    names=sorted({n for pool in pools.values() for n in pool["pool"]})
    states={}
    with concurrent.futures.ThreadPoolExecutor(3) as p:
        for batch in p.map(lambda ns:nt.export(ns,prior.IMPORTS,lean,a.out,env),[names[i:i+256] for i in range(0,len(names),256)]):
            states.update({s["name"]:s for s in batch})
    sc.dump(a.out/"premises.json",states)
    print("PREPARED",len(usable),"/",len(cohort),"premises",len(states),"/",len(names),flush=True)

def evaluate(a,lean,env):
    import numpy as np
    rows=json.loads((a.out/"screen.json").read_text())
    pools=json.loads((a.out/"pools.json").read_text())["pools"]
    raw=json.loads((a.out/"premises.json").read_text())
    names=sorted(raw);states={n:{"idx":i,"state":raw[n]} for i,n in enumerate(names)}
    encoder=ni.Encoder(a.retriever,a.device,a.threads,32)
    t=time.perf_counter();vectors=encoder.premises([raw[n] for n in names]);embedding_seconds=time.perf_counter()-t
    model=TacticModel(a.model,a.device,a.threads,a.beams,a.max_new)
    print("LOADED",model.parameters,"indexed",len(names),"seconds",round(embedding_seconds,2),flush=True)
    lock=model.lock # share one inference lock between the two models
    usable=[r for r in rows if r["elaboration"]=="elaborated"]
    def test(r):
        pool=[n for n in pools[r["case"]]["pool"] if n in raw]
        baseline=sc.attempt(r,tt.plans([]),2,lean,a.out,env,64)
        arms={}
        for arm in ARM_NAMES:
            arms[arm]=search(r,r["initial"],arm,pool,states,vectors,encoder,model,a,lean,a.out,env,lock)
        print(r["case"],"baseline",baseline["proved"],{k:(v["verified"],v["candidate_actions"],v["expanded"]) for k,v in arms.items()},flush=True)
        return {**r,"baseline64":baseline,"arms":arms}
    done=[]
    with concurrent.futures.ThreadPoolExecutor(a.workers) as p:
        for r in p.map(test,usable):
            done.append(r)
            sc.dump(a.out/"results.json",{"rows":done,"cohort_sha256":sc.sha((a.out/"cohort.json").read_bytes()),"model":MODEL,"revision":REVISION,"model_sha256":SHA256,"parameters":model.parameters,"reprover":REPROVER,"retriever":nt.MODEL,"retriever_revision":nt.REVISION,"embedding_seconds":embedding_seconds,"candidate_embeddings":len(names),"cap":a.cap,"expansions":a.expansions,"beams":a.beams,"width":a.width,"input_bytes":a.input_bytes,"max_new":a.max_new,"lanes":a.lanes,"toolchain":sc.lock(lean,a.proofnet)})
    print("RESULT",len(done),{k:sum(r["arms"][k]["verified"] for r in done) for k in ARM_NAMES},"generic64",sum(r["baseline64"]["proved"] for r in done),flush=True)

def main():
    p=argparse.ArgumentParser()
    for k in ("lean","modules","proofnet","index","model","retriever","out"):p.add_argument("--"+k,type=Path,required=True)
    p.add_argument("--stage",choices=("all","prepare","evaluate"),default="all")
    p.add_argument("--device",default="cpu");p.add_argument("--threads",type=int,default=6);p.add_argument("--workers",type=int,default=4)
    p.add_argument("--cap",type=int,default=9);p.add_argument("--expansions",type=int,default=3);p.add_argument("--beams",type=int,default=3)
    p.add_argument("--input-bytes",type=int,default=1152);p.add_argument("--max-new",type=int,default=96);p.add_argument("--width",type=int,default=4);p.add_argument("--lanes",type=int,default=32)
    a=p.parse_args();a.out=a.out.resolve();a.out.mkdir(parents=True,exist_ok=True)
    env=dict(os.environ);env["LEAN_PATH"]=str(a.modules.resolve())+":"+env.get("LEAN_PATH","")
    lean=str(a.lean.resolve())
    if a.stage in ("all","prepare"):prepare(a,lean,env)
    if a.stage in ("all","evaluate"):evaluate(a,lean,env)
if __name__=="__main__":main()

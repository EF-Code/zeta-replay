"""Frozen external textbook evaluation of a pinned learned Lean premise retriever.

No reference proofs, training, or forced hints enter the fresh proof arms.
Names are shortlisted by the same symbolic pool, then reranked with
LeanStateSearch's normalized mean embeddings and context/goal dot fusion.
"""
from __future__ import annotations
import argparse, collections, concurrent.futures, gzip, hashlib, json, os, re, tempfile, time
from pathlib import Path
from discovery import stateful_textbook as sc, textbook_transfer as prior
from discovery import typed_textbook as tt, recursive_textbook as rt

MODEL="ruc-ai4math/LeanStateSearch2025.3"
REVISION="b3507394baec2f1cedcc41e320d956b366ece35b"
UPSTREAM="a622f3f44fc940f7b97277fa2499111f785f9440"
WEIGHTS_SHA256="b71aee0d75d9f6066c8f54e4dccc4f38670bbc691c43dffe2c80c0d806a0ce14"
SALT="zeta-neural-textbook-v1"
LANES=64
WIDTH=4
CAP=64

def frozen(root):
    earlier=[]
    for folder in ("textbook-stateful","typed-textbook"):
        earlier.extend(json.loads(gzip.decompress((sc.ROOT/"experiments"/folder/"cohort.json.gz").read_bytes())))
    exclude={r["case"] for r in earlier}
    seen={re.sub(r"\s+","",r["statement"]) for r in earlier}
    count=sc.COUNT
    try:
        sc.COUNT=10000
        eligible=sc.eligible(root)
    finally:sc.COUNT=count
    fresh=[]
    for family in prior.FAMILIES:
        ordered=sorted((r for r in eligible if r["cohort"]=="fresh" and r["family"]==family and r["case"] not in exclude),key=lambda r:sc.sha(SALT+":"+r["case"]))
        for r in ordered:
            key=re.sub(r"\s+","",r["statement"])
            if key in seen:continue
            fresh.append({**r,"cohort":"neural-fresh"});seen.add(key)
            if sum(x["family"]==family for x in fresh)==3:break
    return fresh

def export(names,prelude,lean,work,env):
    with tempfile.TemporaryDirectory(dir=work) as t:
        path=Path(t)/"states.json"
        inp=" ".join(json.dumps(n,ensure_ascii=False) for n in names)
        src="import NeuralPremises\n"+prelude+"\nset_option maxHeartbeats 0\nset_option maxRecDepth 4096\n"+f"zr_export_states {json.dumps(str(path))} for {inp}\n"
        run=sc.run_lean(lean,work,env,src,timeout=120)
        if run["state"]!="compiled" or not path.exists():raise RuntimeError(run)
        return json.loads(path.read_text())

def prepare(a,lean,env):
    cohort=frozen(a.proofnet);sc.dump(a.out/"cohort.json",cohort)
    assert len(cohort)==18
    hints=json.loads((sc.ROOT/"experiments/textbook-transfer/hints.json").read_text())
    calibration=[{**r,"cohort":"calibration"} for r in prior.source(a.proofnet) if r["case"] in hints]
    def screen(r):
        r=sc.screen_query(r,lean,a.out,env)
        if r["elaboration"]=="elaborated":
            try:
                r["state"]=export(["zr_query"],r["prelude"]+"\naxiom zr_query "+r["statement"],lean,a.out,env)[0]
            except (RuntimeError,IndexError) as e: r["elaboration"]="state_export_failed";r["diagnostic"]=str(e)[:1200]
        return r
    with concurrent.futures.ThreadPoolExecutor(4) as pool:
        rows=list(pool.map(screen,cohort+calibration))
    sc.dump(a.out/"screen.json",rows)
    usable=[r for r in rows if r["elaboration"]=="elaborated"]
    print("screen",collections.Counter((r["cohort"],r["elaboration"]) for r in rows),flush=True)
    pools,total=tt.broad_pool(a.index,usable,a.lanes)
    sc.dump(a.out/"pools.json",{"index_count":total,"index_sha256":sc.sha(a.index.read_bytes()),"pools":pools})
    names=sorted({n for p in pools.values() for n in p["pool"]})
    # Explicitly add nominated hints only for the calibration diagnostic.
    names=sorted(set(names)|{h["lemma"] for h in hints.values()})
    states={}
    batches=[names[i:i+256] for i in range(0,len(names),256)]
    with concurrent.futures.ThreadPoolExecutor(3) as pool:
        for batch in pool.map(lambda ns:export(ns,prior.IMPORTS,lean,a.out,env),batches):
            states.update({s["name"]:s for s in batch})
    sc.dump(a.out/"premises.json",states)
    print("pools",total,len(names),"exported",len(states),flush=True)

def strings(state):
    context="".join("<VAR>"+re.sub(r"\n\s+"," ",x) for x in state["context"])
    return context,"<GOAL>"+re.sub(r"\n\s+"," ",state["goal"])

def verify_model(model):
    with (model/"model.safetensors").open("rb") as f:
        if hashlib.file_digest(f,"sha256").hexdigest()!=WEIGHTS_SHA256:
            raise ValueError("model weights do not match the pinned public checkpoint")

def retrieve(a):
    verify_model(a.model)
    import torch, transformers
    from transformers import AutoModel,AutoTokenizer
    torch.set_num_threads(a.threads)
    model=AutoModel.from_pretrained(a.model,local_files_only=True,trust_remote_code=False,use_safetensors=True).eval()
    tok=AutoTokenizer.from_pretrained(a.model,local_files_only=True,trust_remote_code=False,use_fast=False)
    assert model.config.model_type=="bert" and model.config.num_hidden_layers==6
    pooling=json.loads((a.model/"1_Pooling/config.json").read_text())
    assert pooling["pooling_mode_mean_tokens"] and not pooling["pooling_mode_cls_token"]
    @torch.inference_mode()
    def embed(texts):
        # Length-sorted batches limit wasted padding, then restore input order.
        ids=sorted(range(len(texts)),key=lambda i:len(texts[i]))
        result=torch.empty((len(texts),model.config.hidden_size))
        for start in range(0,len(ids),a.batch):
            ix=ids[start:start+a.batch]
            inputs=tok([texts[i] for i in ix],padding=True,truncation=True,max_length=512,return_tensors="pt")
            h=model(**inputs,return_dict=True).last_hidden_state
            mask=inputs["attention_mask"].unsqueeze(-1)
            vec=torch.nn.functional.normalize((h*mask).sum(1)/mask.sum(1).clamp(min=1),dim=-1)
            result[ix]=vec
            if start%512==0:print("embedding",start,"/",len(ids),flush=True)
        return result
    rows=json.loads((a.out/"screen.json").read_text());pools=json.loads((a.out/"pools.json").read_text())["pools"]
    states=json.loads((a.out/"premises.json").read_text())
    names=sorted(states);ix={n:i for i,n in enumerate(names)}
    usable=[r for r in rows if r["elaboration"]=="elaborated"]
    t=time.perf_counter()
    contexts,goals=zip(*(strings(states[n]) for n in names))
    vectors=(embed(list(contexts))+embed(list(goals)))/2
    queries=embed(["".join(strings(r["state"])) for r in usable])
    hints=json.loads((sc.ROOT/"experiments/textbook-transfer/hints.json").read_text())
    ranked={}
    for i,r in enumerate(usable):
        case=r["case"];pool=pools[case]["pool"];score=queries[i]@vectors.T
        valid=[n for n in pool if n in ix]
        order=sorted(valid,key=lambda n:(-float(score[ix[n]]),n))
        item={"coarse":pool,"neural":order,"scores":{n:float(score[ix[n]]) for n in order},"missing":[n for n in pool if n not in ix]}
        if r["cohort"]=="calibration":
            hint=hints[case]["lemma"]
            item["hint"]={"name":hint,"available":hint in ix,"coarse_rank":pool.index(hint)+1 if hint in pool else None,"neural_rank":order.index(hint)+1 if hint in order else None,"forced_rank":1+sum(float(score[ix[n]])>float(score[ix[hint]]) for n in valid if n!=hint) if hint in ix else None}
        ranked[case]=item
    sc.dump(a.out/"ranked.json",{"model":MODEL,"revision":REVISION,"upstream":UPSTREAM,"weights_sha256":sc.sha((a.model/"model.safetensors").read_bytes()),"torch":torch.__version__,"transformers":transformers.__version__,"parameters":sum(p.numel() for p in model.parameters()),"embedding_seconds":time.perf_counter()-t,"candidate_embeddings":len(names),"rows":ranked})
    print("ranked",len(ranked),flush=True)

def evaluate(a,lean,env):
    rows=[r for r in json.loads((a.out/"screen.json").read_text()) if r["cohort"]=="neural-fresh" and r["elaboration"]=="elaborated"]
    ranks=json.loads((a.out/"ranked.json").read_text())["rows"]
    def test(r):
        rank=ranks[r["case"]]
        # Match candidate availability and search policy in both retrieval arms.
        valid=[n for n in rank["coarse"] if n not in rank["missing"]]
        arms={}
        for label,ns in (("generic",[]),("coarse",valid[:a.width]),("neural",rank["neural"][:a.width])):
            arms[label]=sc.attempt(r,tt.plans(ns),2,lean,a.out,env,a.cap)
        for label,ns in (("recursive_coarse",valid[:a.width]),("recursive_neural",rank["neural"][:a.width])):
            arms[label]=rt.attempt(r,ns,a.cap,4,8,lean,a.out,env)
        print(r["case"],{k:v["proved"] for k,v in arms.items()},flush=True)
        return {**r,"coarse":valid[:a.width],"neural":rank["neural"][:a.width],"arms":arms}
    done=[]
    with concurrent.futures.ThreadPoolExecutor(3) as pool:
        for r in pool.map(test,rows):
            done.append(r);sc.dump(a.out/"results.json",{"rows":done,"cohort_sha256":sc.sha((a.out/"cohort.json").read_bytes()),"width":a.width,"cap":a.cap,"lanes":a.lanes,"toolchain":sc.lock(lean,a.proofnet)})
    print("RESULT",{k:sum(r["arms"][k]["proved"] for r in done) for k in done[0]["arms"]},"/",len(done),flush=True)

def main():
    p=argparse.ArgumentParser()
    for f in ("lean","proofnet","modules","index","model","out"):p.add_argument("--"+f,type=Path,required=True)
    p.add_argument("--lanes",type=int,default=LANES);p.add_argument("--width",type=int,default=WIDTH);p.add_argument("--cap",type=int,default=CAP);p.add_argument("--threads",type=int,default=6);p.add_argument("--batch",type=int,default=32)
    p.add_argument("--stage",choices=("prepare","retrieve","evaluate","all"),default="all")
    a=p.parse_args();a.out=a.out.resolve();a.out.mkdir(parents=True,exist_ok=True)
    env=dict(os.environ);env["LEAN_PATH"]=str(a.modules)+":"+env.get("LEAN_PATH","");lean=str(a.lean.resolve())
    if a.stage in ("prepare","all"):prepare(a,lean,env)
    if a.stage in ("retrieve","all"):retrieve(a)
    if a.stage in ("evaluate","all"):evaluate(a,lean,env)
if __name__=="__main__":main()

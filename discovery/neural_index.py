"""Resumable dense Lean premise index, with exact sharded dot-product search.

The model and input index are locked by hashes. Each shard can be built on
CPU or CUDA; a partially completed index is explicitly marked as incomplete.
The input catalog determines shard membership independent of build order.
"""
from __future__ import annotations
import argparse, hashlib, json, os, tempfile, time
from pathlib import Path
from discovery import neural_textbook as nt, stateful_textbook as sc, textbook_transfer as prior

def hash_file(path):
    h=hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda:f.read(1024*1024),b""):h.update(block)
    return h.hexdigest()

def catalog(path):
    names=[]
    with path.open() as f:
        for line in f:
            n=json.loads(line)["name"]
            if sc.NAME.fullmatch(n) and not n.startswith("_") and "._" not in n and not n.endswith(".recOn"):names.append(n)
    return sorted(set(names))

def atomic_json(path,value):
    with tempfile.NamedTemporaryFile(dir=path.parent,delete=False) as tmp:
        temp=Path(tmp.name)
    try:
        sc.dump(temp,value);os.replace(temp,path)
    finally:temp.unlink(missing_ok=True)

class Encoder:
    def __init__(self,model,device="cpu",threads=6,batch=32):
        nt.verify_model(model)
        import torch
        from transformers import AutoModel,AutoTokenizer
        torch.set_num_threads(threads)
        self.torch=torch;self.device=device;self.batch=batch
        self.model=AutoModel.from_pretrained(model,local_files_only=True,trust_remote_code=False,use_safetensors=True).eval().to(device)
        self.tokenizer=AutoTokenizer.from_pretrained(model,local_files_only=True,trust_remote_code=False,use_fast=False)
        self.dim=self.model.config.hidden_size

    def encode(self,texts):
        import numpy as np
        torch=self.torch
        order=sorted(range(len(texts)),key=lambda i:len(texts[i]))
        out=np.empty((len(texts),self.dim),dtype=np.float32)
        with torch.inference_mode():
            for start in range(0,len(order),self.batch):
                ids=order[start:start+self.batch]
                inp=self.tokenizer([texts[i] for i in ids],padding=True,truncation=True,max_length=512,return_tensors="pt").to(self.device)
                h=self.model(**inp,return_dict=True).last_hidden_state
                mask=inp["attention_mask"].unsqueeze(-1)
                z=torch.nn.functional.normalize((h*mask).sum(1)/mask.sum(1).clamp(min=1),dim=-1)
                out[ids]=z.cpu().numpy()
        return out

    def premises(self,states):
        ctx,goal=zip(*(nt.strings(s) for s in states))
        return (self.encode(list(ctx))+self.encode(list(goal)))/2

    def queries(self,states):
        return self.encode(["".join(nt.strings(s)) for s in states])

def shard_files(out,i):return out/f"{i:06}.json",out/f"{i:06}.npy"

def load_shard(out,i,manifest):
    import numpy as np
    meta,vec=shard_files(out,i)
    d=json.loads(meta.read_text())
    if d["lock"]!=manifest["lock"] or hash_file(vec)!=d["sha256"]:raise ValueError("corrupt or mismatched shard")
    x=np.load(vec,allow_pickle=False,mmap_mode="r")
    if x.dtype!=np.float32 or x.shape!=(len(d["names"]),manifest["dimension"]):raise ValueError("invalid shard shape")
    return d,x

def merge_topk(parts,k):
    # Merge only the local top-k results and preserve deterministic ties.
    return sorted((item for part in parts for item in part),key=lambda x:(-x[0],x[1]))[:k]

def search_vectors(out,queries,k,require_complete=True):
    import numpy as np
    manifest=json.loads((out/"manifest.json").read_text())
    if k<1:raise ValueError("k must be positive")
    if queries.ndim!=2 or queries.shape[1]!=manifest["dimension"] or not np.isfinite(queries).all():raise ValueError("invalid query matrix")
    hits=[[] for _ in queries];indexed=0;complete=0;missing=0
    for i in range(manifest["shards"]):
        meta,vec=shard_files(out,i)
        if not meta.exists():continue
        d,x=load_shard(out,i,manifest)
        names=d["names"];indexed+=len(names);missing+=len(d["missing"]);complete+=1
        scores=queries@x.T
        for j,s in enumerate(scores):
            if not np.isfinite(s).all():raise ValueError("nonfinite scores")
            local=sorted(zip(map(float,s),names),key=lambda x:(-x[0],x[1]))[:k]
            hits[j]=merge_topk((hits[j],local),k)
    if complete==manifest["shards"] and indexed+missing!=manifest["count"]:raise ValueError("catalog count mismatch")
    if require_complete and (complete!=manifest["shards"] or missing):raise ValueError("index incomplete")
    return {"complete":complete==manifest["shards"] and not missing,"shards_built":complete,"shards_total":manifest["shards"],"indexed":indexed,"missing":missing,"hits":[[{"name":n,"score":s} for s,n in h] for h in hits]}

def model_files(model):
    return {str(p.relative_to(model)):hash_file(p) for p in sorted(model.rglob("*")) if p.is_file() and p.suffix in (".json",".safetensors",".txt")}

def build(a):
    import numpy as np
    out=a.out.resolve();out.mkdir(parents=True,exist_ok=True)
    names=catalog(a.index);env=dict(os.environ);env["LEAN_PATH"]=str(a.modules.resolve())+":"+env.get("LEAN_PATH","")
    enc=Encoder(a.model,a.device,a.threads,a.batch)
    lock={"model":nt.MODEL,"revision":nt.REVISION,"model_files":model_files(a.model),"index_sha256":hash_file(a.index),"catalog_sha256":sc.sha(sc.canon(names)),"exporter":sc.sha((sc.SOURCE/"NeuralPremises.lean").read_bytes()),"imports":sc.sha(prior.IMPORTS),"shard_size":a.shard_size,"encoding":"l2-mean, l2-mean, arithmetic-average, f32"}
    manifest={"lock":lock,"count":len(names),"dimension":enc.dim,"shards":(len(names)+a.shard_size-1)//a.shard_size}
    mp=out/"manifest.json"
    if mp.exists():
        if json.loads(mp.read_text())!=manifest:raise ValueError("index manifest mismatch")
    else:atomic_json(mp,manifest)
    end=min(manifest["shards"],a.start+a.max_shards) if a.max_shards is not None else manifest["shards"]
    for i in range(a.start,end):
        meta,vec=shard_files(out,i)
        requested=names[i*a.shard_size:(i+1)*a.shard_size]
        if meta.exists():
            d,_=load_shard(out,i,manifest)
            if sorted(d["names"]+d["missing"])!=requested:raise ValueError("shard membership mismatch")
            print("skip",i,len(d["names"]),flush=True)
            continue
        t=time.perf_counter()
        states=nt.export(requested,prior.IMPORTS,str(a.lean.resolve()),out,env)
        byname={s["name"]:s for s in states}
        found=[n for n in requested if n in byname]
        missing=[n for n in requested if n not in byname]
        vectors=enc.premises([byname[n] for n in found]) if found else np.empty((0,enc.dim),dtype=np.float32)
        with tempfile.NamedTemporaryFile(dir=out,delete=False) as tmp:
            tp=Path(tmp.name);np.save(tmp,vectors,allow_pickle=False)
        try:os.replace(tp,vec)
        finally:tp.unlink(missing_ok=True)
        atomic_json(meta,{"lock":lock,"names":found,"missing":missing,"sha256":hash_file(vec),"seconds":time.perf_counter()-t})
        print("shard",i,"indexed",len(found),"missing",len(missing),"seconds",round(time.perf_counter()-t,2),flush=True)

def main():
    p=argparse.ArgumentParser();s=p.add_subparsers(dest="command",required=True)
    b=s.add_parser("build")
    for f in ("index","model","out","lean","modules"):b.add_argument("--"+f,type=Path,required=True)
    b.add_argument("--shard-size",type=int,default=512);b.add_argument("--start",type=int,default=0);b.add_argument("--max-shards",type=int)
    q=s.add_parser("search");q.add_argument("--out",type=Path,required=True);q.add_argument("--model",type=Path,required=True);q.add_argument("--queries",type=Path,required=True);q.add_argument("--k",type=int,default=10);q.add_argument("--allow-partial",action="store_true")
    for c in (b,q):
        c.add_argument("--device",default="cpu");c.add_argument("--threads",type=int,default=6);c.add_argument("--batch",type=int,default=32)
    a=p.parse_args()
    if a.command=="build":
        if a.shard_size<1 or a.start<0 or (a.max_shards is not None and a.max_shards<1):p.error("invalid shard range")
        build(a)
    else:
        m=json.loads((a.out/"manifest.json").read_text())
        if m["lock"]["model_files"]!=model_files(a.model):raise ValueError("query model differs from index model")
        states=json.loads(a.queries.read_text())
        enc=Encoder(a.model,a.device,a.threads,a.batch)
        print(json.dumps(search_vectors(a.out,enc.queries(states),a.k,not a.allow_partial),indent=2))
if __name__=="__main__":main()

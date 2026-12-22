"""Small real-index audit: compare sharded and monolithic exact search.

This is a same-statement retrieval canary, not a transfer benchmark.
Only run on a deliberately small index, because it materializes all vectors.
"""
import argparse,json,time
from pathlib import Path
from discovery import neural_index as ni, neural_textbook as nt, textbook_transfer as prior
import os

def main():
    import numpy as np
    p=argparse.ArgumentParser()
    for k in ("out","model","lean","modules"):p.add_argument("--"+k,type=Path,required=True)
    p.add_argument("--threads",type=int,default=2);a=p.parse_args()
    out=a.out.resolve();m=json.loads((out/"manifest.json").read_text())
    first,_=ni.load_shard(out,0,m);names=first["names"]
    if len(names)<193:raise ValueError("canary needs a first shard of at least 193 names")
    probe=[names[i] for i in (1,64,128,192)]
    env=dict(os.environ);env["LEAN_PATH"]=str(a.modules.resolve())+":"+env.get("LEAN_PATH","")
    states=nt.export(probe,prior.IMPORTS,str(a.lean.resolve()),out,env)
    if [s["name"] for s in states]!=probe:raise ValueError("missing canary states")
    ni.atomic_json(out/"canary_queries.json",states)
    enc=ni.Encoder(a.model,"cpu",a.threads,32)
    q=enc.queries(states)
    try:ni.search_vectors(out,q,10)
    except ValueError as e:refusal=str(e)
    else:raise AssertionError("expected an incomplete index")
    start=time.perf_counter();res=ni.search_vectors(out,q,10,False);seconds=time.perf_counter()-start
    if res["indexed"]>10000:raise ValueError("audit only supports small partial indexes")
    meta,x=zip(*(ni.load_shard(out,i,m) for i in range(m["shards"]) if ni.shard_files(out,i)[0].exists()))
    names=sum([d["names"] for d in meta],[]);mat=np.concatenate(x)
    control=[sorted(zip(map(float,row),names),key=lambda x:(-x[0],x[1]))[:10] for row in q@mat.T]
    assert [[r["name"] for r in h] for h in res["hits"]]==[[n for _,n in h] for h in control]
    res.update(canaries=[{"name":s["name"],"rank":next((i+1 for i,h in enumerate(hits) if h["name"]==s["name"]),None)} for s,hits in zip(states,res["hits"])],partial_refusal=refusal,exact_bruteforce_match=True,search_seconds=seconds,shard_seconds=[x["seconds"] for x in meta],manifest=m)
    ni.atomic_json(out/"validation.json",res)
    print(json.dumps({k:v for k,v in res.items() if k not in ("hits","manifest")},indent=2))

if __name__=="__main__":main()

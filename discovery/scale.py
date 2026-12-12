"""Increase conjecture breadth and compare trainable ranker widths at fixed data."""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import itertools
import json
import math
from pathlib import Path
import re
import shutil
import subprocess

from discovery import recursive as r
from discovery import run, transfer

ROOT = Path(__file__).resolve().parents[1]
PARENT = ROOT/"experiments/recursive-weights/checkpoints/candidate-1.json"
PARENT_SHA = "ca77f086f64f1c5045d6c7a9e1010324414c43bc03810fc5a492169f08bf88f3"
TRAIN = (("RRDD",""), ("","DDRR"), ("R","DRD"), ("DR","RR"), ("D","DRRR"), ("","RRDD"))
HOLDOUT = (("RDDR",""), ("","RDRD"), ("RD","DD"), ("DR","DRR"), ("RR","DDR"), ("DD","R"))
TRAIN_TOP = 4
CONFIRM_TOP = 1
WIDE = 171
TOL = 1e-10


def slate(family, field):
    coeffs = itertools.product(range(5),repeat=2) if field=="area" else ((1,0),(0,1))
    return [r.Conjecture(family,field,a,b,k) for a,b in coeffs
            for k in range(13 if field=="area" else 6)]


def features(card, wide):
    x = card.feature()
    if not wide:
        return x
    y = x + (float(bool(card.family.pre)),float(bool(card.family.post)),
             len(card.family.pre)/5,len(card.family.post)/5,card.r*card.d/16,
             (card.bias/12)**2,float(card.r==card.d))
    return y + tuple(0.35*a*b for a,b in itertools.combinations(y,2))


def fit(weights, samples, wide, training_families):
    if any(c.family not in training_families or verdict["status"] not in {"proved","refuted"}
           for c,verdict in samples):
        raise ValueError("unverified or held-out row")
    ds = [(features(c,wide), int(verdict["status"]=="proved")) for c,verdict in samples]
    if set(y for _,y in ds)!={0,1}:
        raise ValueError("training needs both verified classes")
    w = list(weights)
    for _ in range(r.FIT["steps"]):
        grad = [0.0]*len(w)
        for x,y in ds:
            z = sum(a*b for a,b in zip(x,w,strict=True))
            error = 1/(1+math.exp(-max(-50,min(50,z))))-y
            for j,v in enumerate(x):
                grad[j] += error*v
        for j,v in enumerate(w):
            w[j] -= r.FIT["rate"]*(grad[j]/len(ds)+(r.FIT["l2"]*v if j else 0))
    return w


def rank(family, weights, top):
    wide = len(weights)==WIDE
    if not wide and len(weights)!=r.WIDTH:
        raise ValueError("unexpected parameter count")
    out = []
    for field in r.FIELDS:
        probes = ("DR","RD") if field=="area" else ("D","R")
        def key(c):
            misses = sum(a!=b for a,b in (c.values(word) for word in probes))
            margin = sum(a*b for a,b in zip(weights,features(c,wide),strict=True))
            return misses,-margin,c.statement.count("+"),r.digest(c.statement.encode())
        out.extend(sorted(slate(family,field),key=key)[:top])
    return out


def verdicts(lean, cards, cache, certificates):
    new = list(dict.fromkeys(c for c in cards if c not in cache))
    with ThreadPoolExecutor(max_workers=4) as pool:
        for c,(verdict,proof) in zip(new,pool.map(lambda card:r.certify(lean,card),new),strict=True):
            cache[c] = verdict
            if proof:
                certificates[c] = proof
    return [(c,cache[c]) for c in cards]


def row(c,v):
    return {"id":c.key,"family":c.family.name,"statement":c.statement,**v}


def winner(panels):
    each = {k:r.decide(panels["incumbent"],panels[k]) for k in ("matched-11","wide-171")}
    eligible = [k for k,(ok,_) in each.items() if ok]
    active = min(eligible,key=lambda k:(-sum(panels[k].values()),k)) if eligible else "incumbent"
    return active, {k:{"passed":ok,"reason":why} for k,(ok,why) in each.items()}


def checkpoint(out,name,weights,data_sha):
    return r.write(out,f"checkpoints/{name}.json",r.canonical({
        "architecture":f"logistic-conjecture-ranker-{len(weights)}",
        "weights":weights,"parent_sha256":PARENT_SHA,"training_sha256":data_sha,
    }))


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean",default="lean")
    p.add_argument("--out",type=Path,required=True)
    a=p.parse_args()
    lean=shutil.which(a.lean)
    if not lean:
        p.error("Lean executable not found")
    version=subprocess.check_output([lean,"--version"],text=True).strip()
    if not re.search(rf"\bversion {re.escape(run.VERSION)},",version):
        p.error(f"requires Lean {run.VERSION}")
    r.frozen_split((*r.SPLITS,(TRAIN,HOLDOUT)))
    seed=PARENT.read_bytes()
    if r.digest(seed)!=PARENT_SHA:
        raise ValueError("initial weights do not match the promoted checkpoint")
    initial=json.loads(seed)["weights"]
    extended=initial+[0.]*(WIDE-len(initial))
    train,holdout=([r.Family(*x) for x in split] for split in (TRAIN,HOLDOUT))
    for family in (*train,*holdout):
        if rank(family,initial,CONFIRM_TOP)!=rank(family,extended,CONFIRM_TOP):
            raise RuntimeError("padding changed initial rankings")
    out=a.out
    out.mkdir(parents=True,exist_ok=False)
    parent=r.write(out,"checkpoints/incumbent.json",seed)
    manifest=r.write(out,"manifest.json",r.canonical({
        "training_families":TRAIN,"heldout_families":HOLDOUT,
        "catalog_per_transformation":sum(len(slate(train[0],s)) for s in r.FIELDS),
        "train_per_field":TRAIN_TOP,"confirmation_per_field":CONFIRM_TOP,
        "probe_count_per_conjecture":2,"optimizer":r.FIT, "parent_sha256":PARENT_SHA,
        "widths":{"matched-11":r.WIDTH,"wide-171":WIDE},
    }))
    cache,certificates={},{}
    chosen=verdicts(lean,[c for fam in train for c in rank(fam,initial,TRAIN_TOP)],cache,certificates)
    samples=[(c,v) for c,v in chosen if v["status"] in {"proved","refuted"}]
    training=r.write(out,"training.json",r.canonical([row(c,v) for c,v in samples]))
    models={"incumbent":initial,
            "matched-11":fit(initial,samples,False,set(train)),
            "wide-171":fit(extended,samples,True,set(train))}
    refs={"incumbent":parent}
    refs.update({k:checkpoint(out,k,w,training["sha256"]) for k,w in models.items() if k!="incumbent"})
    print("fit",len(samples),[(k,sum(abs(x-y)>TOL for x,y in zip(w,extended if len(w)==WIDE else initial,strict=True)))
                             for k,w in models.items()],flush=True)
    scores,detail={},{}
    for name,w in models.items():
        cases=verdicts(lean,[c for fam in holdout for c in rank(fam,w,CONFIRM_TOP)],cache,certificates)
        scores[name]={fam.name:sum(c.family==fam and v["status"]=="proved" for c,v in cases)
                      for fam in holdout}
        detail[name]={"weights":len(w),
                      "changed_weights":sum(abs(x-y)>TOL for x,y in zip(w,extended if len(w)==WIDE else initial,strict=True)),
                      "query_count":len(cases),"proved":sum(scores[name].values()),
                      "by_family":scores[name],"queries":[row(c,v) for c,v in cases],
                      "checkpoint":refs[name]}
    selected,gates=winner(scores)
    defs="".join(f.lean() for f in sorted({c.family for c in certificates},key=lambda x:x.name))
    body=defs+"\n"+"\n".join(certificates.values())
    names=[c.key for c in certificates]
    if not run.check(lean,"",body,names,render=transfer.render):
        raise RuntimeError("combined certificate recheck failed")
    cert=r.write(out,"Certificates.lean",transfer.render(body+"\n"+"".join(
        f"#print axioms {name}\n" for name in names)).encode())
    r.write(out,"run.json",r.canonical({
        "lean":version,"manifest":manifest,"training":training,"certificate":cert,
        "discovery": [row(c,v) for c,v in chosen],
        "admitted":len(samples),"admitted_positives":sum(v["status"]=="proved" for _,v in samples),
        "arms":detail,"gate":gates,"selected":selected,"active":refs[selected],
        "changed_weight_tolerance":TOL,"online_validation_queries_are_not_training_data":True,
    }))
    print("held out",[(k,v["proved"],v["query_count"],v["changed_weights"]) for k,v in detail.items()],
          "active",selected,flush=True)


if __name__=="__main__":
    main()

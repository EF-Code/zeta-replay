"""Paired weight-only trial with fixed probes on disjoint area-law families."""
from __future__ import annotations

import argparse
import itertools
import json
from pathlib import Path
import random
import re
import shutil
import subprocess

from discovery import diagnose_probes as diagnosis
from discovery import recursive as r
from discovery import run, scale, transfer

SEED=20261212
TRAIN_GROUPS=((5,3),(3,5),(4,4))
TEST_GROUPS=((2,6),(6,2),(5,5),(4,6))
TRAIN_PER=8
TEST_PER=15
TRAIN_TOP=3
PROBES=("D","RRR")
CAPS=(6,6,25)


def statistic(f,w):
    return run.Stats.measure(f.pre+w+f.post).area-run.Stats.measure(w).area


def full_signature(f):
    # Split/deduplicate by function, not just by different input strings.
    # These signatures are not an input to the learner or either policy.
    return tuple(statistic(f,w) for w in ("","R","D"))


def group(f):
    return f"{len(f.pre)}+{len(f.post)}"


def sample_protocol():
    rng=random.Random(SEED)
    old=[pair for round_ in r.SPLITS for part in round_ for pair in part]
    old+=list(scale.TRAIN+scale.HOLDOUT+diagnosis.FRESH)
    used={full_signature(r.Family(*x)) for x in old}
    splits=[]
    for groups, per_group in ((TRAIN_GROUPS,TRAIN_PER),(TEST_GROUPS,TEST_PER)):
        selected=[]
        for a,b in groups:
            words=lambda n:["".join(s) for s in itertools.product("DR",repeat=n)]
            candidates=list(itertools.product(words(a),words(b)))
            rng.shuffle(candidates)
            rows=[]
            for x,y in candidates:
                f=r.Family(x,y)
                sig=full_signature(f)
                if sig in used:
                    continue
                used.add(sig)
                rows.append(f)
                if len(rows)==per_group:
                    break
            if len(rows)!=per_group:
                raise ValueError(f"could not sample {per_group} independent laws for shape {(a,b)}")
            selected.extend(rows)
        splits.append(selected)
    return tuple(splits)


def slabs(f):
    vals=tuple(statistic(f,w) for w in PROBES)
    coordinates=[(w.count("R"),w.count("D")) for w in PROBES]
    buckets=[[],[],[]]
    for a,b,c in itertools.product(*(range(v+1) for v in CAPS)):
        mismatches=sum(a*x+b*y+c!=v for (x,y),v in zip(coordinates,vals,strict=True))
        buckets[mismatches].append(r.Conjecture(f,"area",a,b,c))
    if not buckets[0]:
        raise ValueError("probe-compatible bucket empty")
    return buckets


def select(buckets,weights,top):
    shortlist=[]
    for bucket in buckets:
        if not bucket:
            continue
        def key(c):
            return (-sum(v*w for v,w in zip(scale.features(c,True),weights,strict=True)),
                    c.statement.count("+"),r.digest(c.statement.encode()))
        shortlist.extend(sorted(bucket,key=key)[:top-len(shortlist)])
        if len(shortlist)>=top:
            return shortlist
    return shortlist


def tally(rows):
    scores={}
    for c,v in rows:
        k=group(c.family)
        scores[k]=scores.get(k,0)+(v["status"]=="proved")
    return scores


def paired_report(before,after):
    if [c.family for c,_ in before]!=[c.family for c,_ in after]:
        raise ValueError("unpaired evaluation")
    counts={"both":0,"incumbent_only":0,"updated_only":0,"neither":0}
    for (_,a),(_,b) in zip(before,after,strict=True):
        x,y=a["status"]=="proved",b["status"]=="proved"
        counts["both" if x and y else "incumbent_only" if x else "updated_only" if y else "neither"]+=1
    return counts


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
    frozen=scale.PARENT.read_bytes()
    if r.digest(frozen)!=scale.PARENT_SHA:
        raise ValueError("wrong incumbent")
    initial=json.loads(frozen)["weights"]
    parent=initial+[0.]*(scale.WIDE-len(initial))
    train,held=sample_protocol()
    a.out.mkdir(parents=True,exist_ok=False)
    manifest=r.write(a.out,"manifest.json",r.canonical({
        "seed":SEED,"train":[(f.pre,f.post) for f in train],
        "holdout":[(f.pre,f.post) for f in held],"caps":CAPS,"probes":PROBES,
        "optimizer":r.FIT,"evaluation_candidates_per_case":1,"training_candidates_per_case":TRAIN_TOP,
        "input_width":scale.WIDE,"deduplication":"whole affine response on empty, R, and D",
        "parent_source_sha256":scale.PARENT_SHA,
    }))
    cr=r.write(a.out,"incumbent.json",r.canonical({"weights":parent,"source_sha256":scale.PARENT_SHA}))
    cache,certs={},{}
    train_rows=scale.verdicts(lean,[c for f in train for c in select(slabs(f),parent,TRAIN_TOP)],cache,certs)
    accepted=[(c,v) for c,v in train_rows if v["status"] in {"proved","refuted"}]
    data=r.write(a.out,"training.json",r.canonical([scale.row(c,v) for c,v in accepted]))
    updated=scale.fit(parent,accepted,True,set(train))
    trial=r.write(a.out,"candidate.json",r.canonical({"weights":updated,"parent_sha256":cr["sha256"],
                                                   "training_sha256":data["sha256"]}))
    print("trained",len(accepted),"positives",sum(v["status"]=="proved" for _,v in accepted),flush=True)
    panels={"incumbent":[], "updated":[]}
    for f in held:
        buckets=slabs(f)
        panels["incumbent"].extend(select(buckets,parent,1))
        panels["updated"].extend(select(buckets,updated,1))
    scale.verdicts(lean,panels["incumbent"]+panels["updated"],cache,certs)
    before,after=([(c,cache[c]) for c in panels[k]] for k in ("incumbent","updated"))
    counts=paired_report(before,after)
    b,e=tally(before),tally(after)
    promote,reason=r.decide(b,e)
    body="".join(f.lean() for f in sorted({c.family for c in certs},key=lambda f:f.name))+"\n"+"\n".join(certs.values())
    names=[c.key for c in certs]
    if not run.check(lean,"",body,names,render=transfer.render):
        raise RuntimeError("combined certificate failed")
    cert=r.write(a.out,"Certificates.lean",transfer.render(body+"\n"+"".join(f"#print axioms {n}\n" for n in names)).encode())
    r.write(a.out,"run.json",r.canonical({
        "lean":version,"manifest":manifest,"training":data,"incumbent":cr,"candidate":trial,
        "active":trial if promote else cr,"promoted":promote,"gate":reason,
        "changed_weights":sum(abs(a-b)>scale.TOL for a,b in zip(parent,updated,strict=True)),
        "training_cases":len(train),"training_rows":len(accepted),"holdout_cases":len(held),
        "training_positive":sum(v["status"]=="proved" for _,v in accepted),
        "incumbent_proved":sum(b.values()),"candidate_proved":sum(e.values()),"paired":counts,
        "incumbent_by_shape":b,"candidate_by_shape":e,
        "queries":{"incumbent":[scale.row(c,v) for c,v in before],
                   "updated":[scale.row(c,v) for c,v in after]},"certificate":cert,
        "language_model_updated":False,
    }))
    print("paired",counts,"proved",sum(b.values()),sum(e.values()),"gate",reason,flush=True)


if __name__=="__main__":
    main()

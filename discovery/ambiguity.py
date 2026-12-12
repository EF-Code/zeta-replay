"""Skip the third area observation only when the candidate box is already unique."""
from __future__ import annotations

import argparse
from collections import Counter
import itertools
import json
from pathlib import Path
import random
import re
import shutil
import subprocess

from discovery import diagnose_probes as d
from discovery import recursive as r
from discovery import run, scale, transfer, weight_holdout as h

ROOT=Path(__file__).resolve().parents[1]
ARCHIVE=ROOT/"experiments/harder-weight-holdout"
SOURCE_SHA="6cbafb1454b3e3ed6069214f9952bc7860549ceeb683863741dc83b4ee28059b"
FRESH_SHAPES=((3,6),(6,3),(4,5),(5,4))
PER_SHAPE=6
SEED=20261213
PACKED="R"*(h.CAPS[1]+1)+"D"
FORMAL="""
theorem empty_separates_the_alias (a b c a' b' c' : Nat)
    (he : c = c') (hd : b + c = b' + c')
    (hr : 3 * a + c = 3 * a' + c') : a = a' ∧ b = b' ∧ c = c' := by
  omega

theorem packed_bound_six (a b c a' b' c' : Nat) (hb : b ≤ 6) (hb' : b' ≤ 6)
    (he : c = c') (hp : 7 * a + b + c = 7 * a' + b' + c') :
    a = a' ∧ b = b' ∧ c = c' := by
  omega
"""
FORMAL_NAMES=["empty_separates_the_alias","packed_bound_six"]


def fresh_set():
    train, test=h.sample_protocol()
    historic=list(scale.TRAIN+scale.HOLDOUT+d.FRESH)
    historic.extend(x for episode in r.SPLITS for phase in episode for x in phase)
    used={h.full_signature(f) for f in (*train,*test,*map(lambda p:r.Family(*p),historic))}
    rng=random.Random(SEED)
    rows=[]
    for a,b in FRESH_SHAPES:
        words=lambda n:["".join(w) for w in itertools.product("DR",repeat=n)]
        candidates=list(itertools.product(words(a),words(b)))
        rng.shuffle(candidates)
        selected=[]
        for p,s in candidates:
            f=r.Family(p,s)
            signature=h.full_signature(f)
            if signature not in used:
                selected.append(f)
                used.add(signature)
            if len(selected)==PER_SHAPE:
                break
        if len(selected)!=PER_SHAPE:
            raise ValueError("not enough new signatures")
        rows.extend(selected)
    return rows


def observe(f,w):
    return h.statistic(f,w)


def guard(f,survivors,*,always=False,probe=observe):
    """Explicit callback makes the extra observation observable in tests."""
    extra=always or len(survivors)>1
    if not survivors:
        return None,[],extra
    got=probe(f,"") if extra else None
    narrowed=[c for c in survivors if not extra or c.bias==got]
    return (narrowed[0] if len(narrowed)==1 else None,
            [{"word":"","response":got}] if extra else [], extra)


def packed(f,probe=observe):
    c=probe(f,"")
    n=probe(f,PACKED)-c
    if n<0:
        return None
    a,b=divmod(n,h.CAPS[1]+1)
    return r.Conjecture(f,"area",a,b,c) if a<=h.CAPS[0] and c<=h.CAPS[2] else None


def get_archived():
    raw=(ARCHIVE/"run.json").read_bytes()
    if r.digest(raw)!=SOURCE_SHA:
        raise ValueError("archive run differs from the pinned input")
    old=json.loads(raw)
    manifest=(ARCHIVE/old["manifest"]["file"]).read_bytes()
    if r.digest(manifest)!=old["manifest"]["sha256"]:
        raise ValueError("manifest integrity check failed")
    def weights(which):
        ref=old[which]
        raw_weights=(ARCHIVE/ref["file"]).read_bytes()
        if r.digest(raw_weights)!=ref["sha256"]:
            raise ValueError("checkpoint integrity check failed")
        return json.loads(raw_weights)["weights"]
    return old,[r.Family(*p) for p in json.loads(manifest)["holdout"]],{
        "incumbent":weights("incumbent"),"updated":weights("candidate")}


def render(body):
    return transfer.render(body)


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
    old, archive, weights=get_archived()
    cache,certs={},{}
    groups={}
    for split,fs in (("archived",archive),("fresh",fresh_set())):
        all_rows=[]
        for f in fs:
            b=h.slabs(f)
            first={k:h.select(b,w,1)[0] for k,w in weights.items()}
            chosen, observations, triggered=guard(f,b[0])
            force,_,_=guard(f,b[0],always=True)
            mix=packed(f)
            if not chosen or not (chosen==force==mix):
                raise RuntimeError(f"ambiguous or inconsistent observed formula: {f.name}")
            all_rows.append((f,first,chosen,observations,triggered,len(b[0])))
        scale.verdicts(lean,[c for _,first,chosen,*_ in all_rows for c in (*first.values(),chosen)],cache,certs)
        rows=[]
        for f,first,chosen,obs,triggered,bucket_size in all_rows:
            row={"family":f.name,"initial_survivors":bucket_size,"extra_observation":obs,
                 "triggered":triggered,"guarded":scale.row(chosen,cache[chosen])}
            row|={k:scale.row(c,cache[c]) for k,c in first.items()}
            rows.append(row)
        if split=="archived":
            for arm in weights:
                actual=[(x[arm]["id"],x[arm]["status"]) for x in rows]
                expected=[(x["id"],x["status"]) for x in old["queries"][arm]]
                if actual!=expected:
                    raise RuntimeError("archived fixed-two rankings or verdicts did not reproduce")
        triggered=sum(x["triggered"] for x in rows)
        groups[split]={"cases":len(rows),"extra_probes":triggered,"saved_vs_always":len(rows)-triggered,
            "guarded_probe_count":2*len(rows)+triggered,
            "always_probe_count":3*len(rows),"packed_probe_count":2*len(rows),
            "guarded_input_steps":sum(map(len,h.PROBES))*len(rows),
            "packed_input_steps":len(PACKED)*len(rows),
            "proved":{k:sum(x[k]["status"]=="proved" for x in rows)
                      for k in (*weights,"guarded")},
            "size_histogram":dict(Counter(x["initial_survivors"] for x in rows)),
            "rows":rows}
        print(split,len(rows),triggered,groups[split]["proved"],flush=True)
    defs="".join(f.lean() for f in sorted({c.family for c in certs},key=lambda f:f.name))
    body=FORMAL+"\n"+defs+"\n".join(certs.values())
    names=FORMAL_NAMES+[c.key for c in certs]
    if not run.check(lean,"",body,names,render=render):
        raise RuntimeError("combined certificate failed")
    a.out.mkdir(parents=True,exist_ok=False)
    ref=r.write(a.out,"Certificates.lean",render(body+"\n"+"".join(
        f"#print axioms {n}\n" for n in names)).encode())
    r.write(a.out,"run.json",r.canonical({
        "lean":version,"source_sha256":SOURCE_SHA,"fresh_seed":SEED,
        "fresh_shapes":FRESH_SHAPES,"initial_probes":h.PROBES,"conditional_probe":"",
        "packed_probes":["",PACKED],"always_and_packed_match_guarded_on_all_cases":True,
        "groups":groups,"certificate":ref,"training_performed":False,
    }))


if __name__=="__main__":
    main()

"""Intervene on probes, not weights, and model the affine coefficient aliases."""
from __future__ import annotations

import argparse
from collections import Counter
import itertools
import json
from pathlib import Path
import re
import shutil
import subprocess

from discovery import recursive as r
from discovery import run, scale, transfer

ROOT = Path(__file__).resolve().parents[1]
ARCHIVE = ROOT/"experiments/scaled-recursive-weights"
FRESH = (("RRR","DDDR"),("DDR","RDDR"))
BASE = ("DR","RD")
BASIS = ("","D","R")
PACKED = ("","RRRRRD")
FORMAL = """
def areaSignal (a b c rights downs : Nat) : Nat := a * rights + b * downs + c

theorem mixed_probes_alias :
    areaSignal 1 0 0 1 1 = areaSignal 0 1 0 1 1 ∧
    areaSignal 1 0 0 1 0 ≠ areaSignal 0 1 0 1 0 := by decide

theorem basis_identifies (a b c a' b' c' : Nat)
    (h0 : areaSignal a b c 0 0 = areaSignal a' b' c' 0 0)
    (hD : areaSignal a b c 0 1 = areaSignal a' b' c' 0 1)
    (hR : areaSignal a b c 1 0 = areaSignal a' b' c' 1 0) :
    a = a' ∧ b = b' ∧ c = c' := by
  simp only [areaSignal, Nat.mul_zero, Nat.mul_one, Nat.add_zero, Nat.zero_add] at *
  omega

theorem packed_identifies (a b c a' b' c' : Nat) (hb : b ≤ 4) (hb' : b' ≤ 4)
    (h0 : areaSignal a b c 0 0 = areaSignal a' b' c' 0 0)
    (hP : areaSignal a b c 5 1 = areaSignal a' b' c' 5 1) :
    a = a' ∧ b = b' ∧ c = c' := by
  simp only [areaSignal, Nat.mul_zero, Nat.mul_one, Nat.add_zero, Nat.zero_add] at *
  omega

theorem packed_outside_bound_alias :
    areaSignal 0 5 0 0 0 = areaSignal 1 0 0 0 0 ∧
    areaSignal 0 5 0 5 1 = areaSignal 1 0 0 5 1 ∧
    areaSignal 0 5 0 0 1 ≠ areaSignal 1 0 0 0 1 := by decide
"""
FORMAL_NAMES = ["mixed_probes_alias","basis_identifies","packed_identifies","packed_outside_bound_alias"]


def report_geometry(probes):
    counts = [(w.count("R"),w.count("D")) for w in probes]
    signatures = Counter(tuple(a*x+b*y+c for x,y in counts)
                         for a,b,c in itertools.product(range(5),range(5),range(13)))
    return {"vectors":[[x,y,1] for x,y in counts],"signatures":len(signatures),
            "largest_bucket":max(signatures.values()),"probes":list(probes),
            "input_steps":sum(map(len,probes))}


def choose_equal_step_pair():
    # Search only the coefficient box, with no access to task labels or weights.
    words = ["R"*a+"D"*b for a,b in itertools.product(range(5),repeat=2) if a+b<=4]
    pairs = [p for p in itertools.combinations(words,2) if sum(map(len,p))==4]
    return min(pairs,key=lambda p:(
        -report_geometry(p)["signatures"],report_geometry(p)["largest_bucket"],p,
    ))


def shortlist(family, weights, probes):
    wide = len(weights)==scale.WIDE
    output=[]
    for field in r.FIELDS:
        words = probes if field=="area" else ("D","R")
        def key(c):
            misses=sum(x!=y for x,y in (c.values(w) for w in words))
            margin=sum(a*b for a,b in zip(weights,scale.features(c,wide),strict=True))
            return misses,-margin,c.statement.count("+"),r.digest(c.statement.encode())
        output.append(min(scale.slate(family,field),key=key))
    return output


def fetch_weights(source):
    out={}
    for name,arm in source["arms"].items():
        ref=arm["checkpoint"]
        data=(ARCHIVE/ref["file"]).read_bytes()
        if r.digest(data)!=ref["sha256"]:
            raise ValueError("frozen checkpoint hash mismatch")
        out[name]=json.loads(data)["weights"]
    return out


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
    r.frozen_split((*r.SPLITS,(scale.TRAIN,(*scale.HOLDOUT,*FRESH))))
    source_raw=(ARCHIVE/"run.json").read_bytes()
    source=json.loads(source_raw)
    weights=fetch_weights(source)
    groups={"archived":[r.Family(*v) for v in scale.HOLDOUT],"fresh":[r.Family(*v) for v in FRESH]}
    probe_sets={"original":BASE,"equal_steps_pair":choose_equal_step_pair(),"basis":BASIS,"packed":PACKED}
    if not run.check(lean,"",FORMAL,FORMAL_NAMES,render=transfer.render):
        raise RuntimeError("analytic Lean claims did not check")
    table,cache,cert={},{},{}
    for name,probes in probe_sets.items():
        table[name]={}
        for group,families in groups.items():
            table[name][group]={}
            for arm,w in weights.items():
                picked=[c for family in families for c in shortlist(family,w,probes)]
                if name=="original" and group=="archived":
                    if [c.key for c in picked]!=[x["id"] for x in source["arms"][arm]["queries"]]:
                        raise RuntimeError("frozen baseline selection not reproduced")
                rows=scale.verdicts(lean,picked,cache,cert)
                if name=="original" and group=="archived":
                    if [v["status"] for _,v in rows]!=[x["status"] for x in source["arms"][arm]["queries"]]:
                        raise RuntimeError("frozen baseline Lean verdicts not reproduced")
                table[name][group][arm]={
                    "proved":sum(v["status"]=="proved" for _,v in rows),"queries":len(rows),
                    "areas_proved":sum(c.field=="area" and v["status"]=="proved" for c,v in rows),
                    "rows":[{"id":c.key,"statement":c.statement,**v} for c,v in rows],
                }
        print(name, report_geometry(probes),{g:{a:v["proved"] for a,v in arms.items()}
                                             for g,arms in table[name].items()},flush=True)
    definitions="".join(f.lean() for f in sorted({c.family for c in cert},key=lambda f:f.name))
    body=FORMAL+"\n"+definitions+"\n".join(cert.values())
    names=FORMAL_NAMES+[c.key for c in cert]
    if not run.check(lean,"",body,names,render=transfer.render):
        raise RuntimeError("combined proof audit failed")
    a.out.mkdir(parents=True,exist_ok=False)
    ref=r.write(a.out,"Certificates.lean",transfer.render(body+"\n"+"".join(
        f"#print axioms {name}\n" for name in names)).encode())
    result={"lean":version,"source_sha256":r.digest(source_raw),"fresh_families":FRESH,
            "checkpoint_sha256":{k:x["checkpoint"]["sha256"] for k,x in source["arms"].items()},
            "probe_geometry":{k:report_geometry(v) for k,v in probe_sets.items()},
            "results":table,"certificate":ref,"training_performed":False}
    r.write(a.out,"run.json",r.canonical(result))


if __name__=="__main__":
    main()

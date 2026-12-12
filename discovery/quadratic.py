"""Design probes for a seven-coefficient area grammar and check the proposals."""
from __future__ import annotations

import argparse
from collections import Counter
from dataclasses import dataclass
from itertools import product
import json
from pathlib import Path
import re
import shutil
import subprocess

from discovery import recursive as core
from discovery import run, transfer

SUPPORT = (Path(__file__).with_name("Quadratic.lean")).read_text()
HELPERS = ("qRightsAppend qDownsAppend qAreaAppend qReverseRights qReverseDowns "
           "qReverseArea qSwapRights qSwapDowns qSwapArea qBasisIdentifies "
           "qTripleOutsideGrammar").split()
PANELS = {"affine_basis":("", "D", "R"),
          "count_basis":("", "D", "R", "DD", "RR", "DR"),
          "order_aware_basis":("", "D", "R", "DD", "RR", "DR", "RD")}
TRANSFORM = {
    "qRepeat":lambda x:x+x,
    "qMirror":lambda x:x+x[::-1],
    "qSwapTail":lambda x:x+x.translate(run.FLIP),
    "qSwapHead":lambda x:x.translate(run.FLIP)+x,
    "qTriple":lambda x:x+x+x,
}
LIMITS = (2,1,2,1,2,2,2)
TERMS = ("area xs","(rights xs * rights xs)","(rights xs * downs xs)",
         "(downs xs * downs xs)","rights xs","downs xs","1")


def coordinates(word):
    s=run.Stats.measure(word)
    a,b=s.rights,s.downs
    return (s.area,a*a,a*b,b*b,a,b,1)


@dataclass(frozen=True)
class Formula:
    coeffs: tuple[int,...]

    def on(self, vector):
        return sum(a*b for a,b in zip(self.coeffs,vector,strict=True))

    def lean(self):
        terms=[]
        for k,s in zip(self.coeffs,TERMS,strict=True):
            if not k:
                continue
            terms.append(str(k) if s=="1" else s if k==1 else f"{k} * {s}")
        return " + ".join(terms) or "0"

    def key(self):
        return (sum(x!=0 for x in self.coeffs), sum(self.coeffs), self.coeffs)


def grammar():
    return [Formula(v) for v in product(*(range(k+1) for k in LIMITS))]


def geometry(book, probes):
    xs=list(map(coordinates,probes))
    counts=Counter(tuple(f.on(x) for x in xs) for f in book)
    return {"distinct_signatures":len(counts),"largest_alias_group":max(counts.values()),
            "vectors":xs}


def compatible(book,name,probes):
    xs=list(map(coordinates,probes))
    y=[run.Stats.measure(TRANSFORM[name](w)).area for w in probes]
    return [f for f in book if all(f.on(x)==v for x,v in zip(xs,y,strict=True))]


def adaptive(book,name):
    """Select each next probe by minimizing the largest remaining bucket."""
    pool={w:coordinates(w) for w in run.words(0,3)}
    steps=[]
    survivors=book
    estimated_candidates=0
    while len(survivors)>1 and len(steps)<7:
        def key(w):
            bucket=Counter(f.on(pool[w]) for f in survivors)
            return max(bucket.values()),sum(v*v for v in bucket.values()),len(w),w
        estimated_candidates+=len(pool)*len(survivors)
        w=min(pool,key=key)
        x=pool.pop(w)
        y=run.Stats.measure(TRANSFORM[name](w)).area
        survivors=[f for f in survivors if f.on(x)==y]
        steps.append({"word":w,"observation":y,"remaining":len(survivors)})
    return survivors,steps,estimated_candidates


def render(body):
    return transfer.render(SUPPORT+"\n"+body)


def verify(lean, name, f):
    thm="law_"+name+"_"+"_".join(map(str,f.coeffs))
    statement=f"area ({name} xs) = {f.lean()}"
    witness=None
    for w in run.words(0,4):
        lhs=run.Stats.measure(TRANSFORM[name](w)).area
        rhs=f.on(coordinates(w))
        if lhs!=rhs:
            witness={"word":w, "lhs":lhs, "rhs":rhs}
            break
    if witness is None:
        proof = (f"theorem {thm} (xs : List Step) : {statement} := by\n"
                 "  simp only ["+name+", qAreaAppend, qReverseDowns, qSwapDowns, qSwapRights]\n"
                 "  try have hRev := qReverseArea xs\n"
                 "  try have hSwap := qSwapArea xs\n"
                 "  omega\n")
        status="proved"
    else:
        ws=", ".join({"D":"down","R":"right"}[s] for s in witness["word"])
        pred=re.sub(r"\bxs\b",f"([{ws}] : List Step)",statement)
        proof=f"theorem {thm} : ¬ ({pred}) := by decide\n"
        status="refuted"
    if not run.check(lean,"",proof,[thm],render=render):
        raise RuntimeError(f"Lean did not check {thm!r}")
    return {"status":status,"statement":statement,"coefficients":f.coeffs,
            "witness":witness},thm,proof


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean",default="lean")
    p.add_argument("--out",required=True,type=Path)
    a=p.parse_args()
    lean=shutil.which(a.lean)
    if not lean:
        p.error("Lean executable not found")
    version=subprocess.check_output([lean,"--version"],text=True).strip()
    if not re.search(rf"\bversion {re.escape(run.VERSION)},",version):
        p.error(f"requires Lean {run.VERSION}")
    book=grammar()
    results,cache,certs={},{},{}
    for panel,probes in PANELS.items():
        rows={}
        for name in TRANSFORM:
            choices=compatible(book,name,probes)
            if not choices:
                rows[name]={"status":"no_compatible_formula","compatible":0}
                continue
            f=min(choices,key=Formula.key)
            if (name,f) not in cache:
                verdict,thm,proof=verify(lean,name,f)
                cache[name,f]=verdict
                certs[thm]=proof
            rows[name]={"compatible":len(choices),**cache[name,f]}
        results[panel]={"probes":probes,"geometry":geometry(book,probes),"targets":rows}
        print(panel,results[panel]["geometry"]["distinct_signatures"],
              {k:(v["status"],v["compatible"]) for k,v in rows.items()},flush=True)
    exploratory={}
    for name in TRANSFORM:
        choices,steps,cost=adaptive(book,name)
        row={"probes":steps,"model_predictions_for_selection":cost,"compatible":len(choices)}
        if not choices:
            row["status"]="no_compatible_formula"
        elif len(choices)>1:
            row["status"]="unresolved_ambiguity"
        else:
            f=choices[0]
            if (name,f) not in cache:
                verdict,thm,proof=verify(lean,name,f)
                cache[name,f]=verdict
                certs[thm]=proof
            row.update(cache[name,f])
        exploratory[name]=row
    print("adaptive", {k:(v["status"],len(v["probes"])) for k,v in exploratory.items()},flush=True)
    names=["ZetaDiscovery."+h for h in HELPERS]+list(certs)
    body="\n".join(certs.values())
    if not run.check(lean,"",body,names,render=render):
        raise RuntimeError("combined proof certificate failed")
    a.out.mkdir(parents=True,exist_ok=False)
    ref=core.write(a.out,"Certificates.lean",render(body+"\n"+"".join(
        f"#print axioms {name}\n" for name in names)).encode())
    core.write(a.out,"run.json",core.canonical({
        "lean":version,"formula_count":len(book),"coefficient_caps":LIMITS,
        "feature_order":TERMS,"out_of_grammar_control":"qTriple",
        "result":results,"exploratory_adaptive":exploratory,"certificate":ref,"trained":False,
    }))


if __name__=="__main__":
    main()

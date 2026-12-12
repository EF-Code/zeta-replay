"""Bounded propose / Lean-check / update / compare / promote-or-rollback loop."""
from __future__ import annotations

import argparse
from dataclasses import asdict, dataclass
import hashlib
import itertools
import json
import math
from pathlib import Path
import re
import shutil
import subprocess

from discovery import run, transfer

FIELDS = ("rights", "downs", "area")
# Transformations are (prefix, suffix). Split by the whole transformation.
SPLITS = (
    ((("RRD",""), ("","DRR")), (("RDR",""), ("","DDR"))),
    ((("DRD",""), ("","RDR")), (("DDR",""), ("","DRD"))),
)
DISCOVERY_TOP = 2
HOLDOUT_TOP = 1
FIT = {"steps":320, "rate":0.25, "l2":0.03}
WIDTH = 11


@dataclass(frozen=True)
class Family:
    pre: str
    post: str

    @property
    def name(self):
        return f"path_{self.pre or 'nil'}_{self.post or 'nil'}"

    def lean(self):
        step = {"R":"right", "D":"down"}
        rhs = "xs"
        for char in self.post:
            rhs = f"({rhs} ++ [{step[char]}])"
        for char in reversed(self.pre):
            rhs = f"{step[char]} :: ({rhs})"
        return f"def {self.name} (xs : List Step) : List Step := {rhs}\n"


@dataclass(frozen=True)
class Conjecture:
    family: Family
    field: str
    r: int
    d: int
    bias: int

    @property
    def key(self):
        return f"law_{self.family.name}_{self.field}_{self.r}_{self.d}_{self.bias}"

    @property
    def statement(self):
        parts = ["area xs"] if self.field == "area" else []
        for coefficient, name in ((self.r, "rights"), (self.d, "downs")):
            if coefficient == 1:
                parts.append(f"{name} xs")
            elif coefficient:
                parts.append(f"{coefficient} * {name} xs")
        if self.bias:
            parts.append(str(self.bias))
        return f"{self.field} ({self.family.name} xs) = " + (" + ".join(parts) or "0")

    def values(self, word):
        before = run.Stats.measure(word)
        after = run.Stats.measure(self.family.pre + word + self.family.post)
        lhs = getattr(after, self.field)
        rhs = self.r*before.rights + self.d*before.downs + self.bias
        if self.field == "area":
            rhs += before.area
        return lhs, rhs

    def feature(self):
        ar = self.field == "area"
        prefix = bool(self.family.pre)
        # No label, witness, proof, statement identifier or transformation identity.
        return (1.0, float(ar), self.r/3, self.d/3, self.bias/6,
                float(self.r > 0), float(self.d > 0),
                float(ar and prefix)*self.r/3, float(ar and prefix)*self.d/3,
                float(ar and not prefix)*self.r/3, float(ar and not prefix)*self.d/3)


def catalog(family, field):
    coeffs = itertools.product(range(4), repeat=2) if field == "area" else ((1,0),(0,1))
    return [Conjecture(family,field,r,d,k) for r,d in coeffs
            for k in range(7 if field == "area" else 4)]


def frozen_split(splits):
    seen = set()
    for discovery, confirm in splits:
        if not discovery or not confirm:
            raise ValueError("each round needs discovery and confirmation families")
        for pair in (*discovery,*confirm):
            if pair in seen or len(pair) != 2 or not (pair[0] or pair[1]) or any(
                set(word)-set("DR") for word in pair
            ):
                raise ValueError(f"invalid or reused transformation {pair!r}")
            seen.add(pair)


def canonical(x):
    return (json.dumps(x,sort_keys=True,ensure_ascii=False,separators=(",",":"),allow_nan=False)+"\n").encode()


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def predict(c, weights):
    return sum(x*w for x,w in zip(c.feature(),weights,strict=True))


def shortlisted(fam, weights, top):
    ordered = []
    for field in FIELDS:
        def key(c):
            probes = ("DR","RD") if field == "area" else ("D","R")
            misses = sum(a != b for a,b in (c.values(w) for w in probes))
            return (misses,-predict(c,weights),c.statement.count("+"),digest(c.statement.encode()))
        ordered += sorted(catalog(fam,field),key=key)[:top]
    return ordered


def certify(lean, c):
    def render(body):
        return transfer.render(c.family.lean() + "\n" + body)

    witness = None
    for word in run.words(0,4):
        left,right = c.values(word)
        if left != right:
            witness = {"word":word,"lhs":left,"rhs":right}
            break
    if witness is None:
        proof = (f"theorem {c.key} (xs : List Step) : {c.statement} := by\n"
                 f"  simp only [{c.family.name}, rights, downs, area, rights_append_step, "
                 "downs_append_step, area_append_step] <;> omega\n")
        proposed = "proved"
    else:
        steps = ", ".join({"D":"down","R":"right"}[s] for s in witness["word"])
        predicate = re.sub(r"\bxs\b", f"([{steps}] : List Step)", c.statement)
        proof = f"theorem {c.key} : ¬ ({predicate}) := by decide\n"
        proposed = "refuted"
    if not run.check(lean,"",proof,[c.key],render=render):
        return {"status":"unknown", "witness":witness}, None
    return {"status":proposed,"witness":witness}, proof


def decide(parent, challenger):
    if parent.keys() != challenger.keys() or not parent:
        raise ValueError("evaluation families do not match")
    if any(challenger[f] < v for f,v in parent.items()):
        return False,"regression_on_confirmation_family"
    if sum(challenger.values()) <= sum(parent.values()):
        return False,"no_strict_confirmation_gain"
    return True,"strict_confirmation_gain_no_family_regression"


def learn(start, corpus, permitted):
    samples = []
    for c,result in corpus.values():
        if c.family not in permitted or result["status"] not in {"proved","refuted"}:
            raise ValueError("unverified result or confirmation leakage")
        samples.append((c.feature(), int(result["status"] == "proved")))
    if set(y for _,y in samples) != {0,1}:
        raise ValueError("need both Lean-checked classes")
    w = list(start)
    # Same warm-start optimizer schedule every round; no confirmation input.
    for _ in range(FIT["steps"]):
        grad = [0.0]*len(w)
        for x,y in samples:
            z = sum(t*q for t,q in zip(x,w,strict=True))
            err = 1/(1+math.exp(-z))-y
            for j,v in enumerate(x):
                grad[j] += err*v
        for j,v in enumerate(w):
            w[j] -= FIT["rate"]*(grad[j]/len(samples) + (FIT["l2"]*v if j else 0))
    return w


def write(out, name, payload):
    path = out/name
    path.parent.mkdir(parents=True,exist_ok=True)
    path.write_bytes(payload)
    return {"file":name,"sha256":digest(payload)}


def checkpoint(out, name, weights, parent=None, dataset=None):
    return write(out,f"checkpoints/{name}.json", canonical({
        "architecture":"logistic-conjecture-ranker-v1","weights":weights,
        "parent_sha256":parent,"training_sha256":dataset,
    }))


def experiment(lean, version, out):
    frozen_split(SPLITS)
    out.mkdir(parents=True,exist_ok=False)
    plan = write(out,"manifest.json",canonical({
        "rounds":SPLITS,"train_queries_per_field":DISCOVERY_TOP,
        "holdout_queries_per_field":HOLDOUT_TOP,"optimizer":FIT,
        "scope":"CPU ranker only; disjoint path transformations, not disjoint mathematical domains",
    }))
    incumbent = [0.0]*WIDTH
    live = checkpoint(out,"initial",incumbent)
    replay, permit, checked, certs = {}, set(), {}, {}
    details = []
    def measure(weights, families, top):
        scores, records = {}, []
        for fam in families:
            scores[fam.name] = 0
            for c in shortlisted(fam,weights,top):
                if c not in checked:
                    result, proof = certify(lean,c)
                    checked[c] = result
                    if proof:
                        certs[c] = proof
                result = checked[c]
                scores[fam.name] += result["status"] == "proved"
                records.append((c,result))
        return scores,records

    def log(records):
        return [{"id":c.key,"family":c.family.name,"statement":c.statement,**r} for c,r in records]

    for turn,(disc, held) in enumerate(SPLITS,1):
        disc = [Family(*pair) for pair in disc]
        held = [Family(*pair) for pair in held]
        permit.update(disc)
        parent = live
        _, discover = measure(incumbent,disc,DISCOVERY_TOP)
        for c,result in discover:
            if result["status"] in {"proved","refuted"}:
                replay[c.key] = (c,result)
        dataset = write(out,f"training/round-{turn}.json",canonical(log(replay.values())))
        w = learn(incumbent,replay,permit)
        trial = checkpoint(out,f"candidate-{turn}",w,parent["sha256"],dataset["sha256"])
        before,parent_log = measure(incumbent,held,HOLDOUT_TOP)
        after,candidate_log = measure(w,held,HOLDOUT_TOP)
        promote,reason = decide(before,after)
        if promote:
            incumbent,live = w,trial
        details.append({
            "round":turn,"parent":parent,"candidate":trial,"training":dataset,
            "training_totals":{k:sum(r["status"]==k for _,r in replay.values())
                               for k in ("proved","refuted")},
            "discovery":log(discover),"parent_scores":before,"candidate_scores":after,
            "parent_queries":log(parent_log),"candidate_queries":log(candidate_log),
            "max_abs_weight_change":max(abs(a-b) for a,b in zip(w, json.loads((out/parent["file"]).read_bytes())["weights"],strict=True)),
            "promoted":promote,"gate_reason":reason,"incumbent_after":live,
        })
        print(turn, before, after, reason, flush=True)
    family_defs = "".join(f.lean() for f in sorted({c.family for c in certs},key=lambda f:f.name))
    body = family_defs+"\n"+"\n".join(certs.values())
    names = [c.key for c in certs]
    if not run.check(lean,"",body,names,render=transfer.render):
        raise RuntimeError("combined certificate recheck failed")
    checked_file = write(out,"Certificates.lean",transfer.render(body+"\n"+"".join(
        f"#print axioms {name}\n" for name in names)).encode())
    write(out,"run.json",canonical({"lean":version,"manifest":plan,"rounds":details,
                                   "certificates":checked_file,"active":live}))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean",default="lean")
    p.add_argument("--out",type=Path,required=True)
    a = p.parse_args()
    lean = shutil.which(a.lean)
    if not lean:
        p.error("Lean executable not found")
    version = subprocess.check_output([lean,"--version"],text=True).strip()
    if not re.search(rf"\bversion {re.escape(run.VERSION)},",version):
        p.error(f"requires Lean {run.VERSION}")
    experiment(lean,version,a.out)


if __name__ == "__main__":
    main()

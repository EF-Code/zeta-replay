"""Choose two probe words on a source family and transfer them without refitting."""
from __future__ import annotations

import argparse
from dataclasses import replace
import hashlib
import itertools
import json
import re
import shutil
import subprocess
from pathlib import Path

from discovery import rank, run, transfer

POOL = ("D", "R", "DR", "RD")
FIXED = ("D", "R")
WEAVE = """
namespace ZetaDiscovery
open Step

def wovenPath : List Step → List Step
  | [] => []
  | down :: xs => down :: right :: wovenPath xs
  | right :: xs => right :: down :: wovenPath xs

def triangular : Nat → Nat
  | 0 => 0
  | n + 1 => triangular n + n

end ZetaDiscovery
"""


def length(s):
    return s.rights + s.downs


def tri(s):
    n = length(s)
    return n * (n - 1) // 2


WEAVE_RIGHT = {
    "length": ("xs.length", length, 1),
    "right_count": ("rights xs", lambda s: s.rights, 1),
    "triangle": ("triangular xs.length", tri, 2),
    "triangle_right": ("triangular xs.length + rights xs", lambda s: tri(s) + s.rights, 2),
    "triangle_down": ("triangular xs.length + downs xs", lambda s: tri(s) + s.downs, 2),
    # Fails on length 3 but agrees with triangle_right on every word in the probe pool.
    "triangle_right_tail": ("triangular xs.length + rights xs + (xs.length - 2)",
                             lambda s: tri(s) + s.rights + max(0, length(s) - 2), 2),
}


def weave_catalog():
    cards = []
    for field in ("rights", "downs", "area"):
        for key, (rhs, evaluate, degree) in WEAVE_RIGHT.items():
            def mismatch(w, left=field, right=evaluate):
                transformed = "".join({"D":"DR", "R":"RD"}[step] for step in w)
                return getattr(run.Stats.measure(transformed), left) != right(run.Stats.measure(w))
            c = rank.describe(f"weave_{field}_{key}", f"{field} (wovenPath xs) = {rhs}", mismatch)
            size = len(re.findall(r"\+|\*|-|\brights\b|\bdowns\b|\blength\b|\btriangular\b", rhs))
            cards.append(replace(c, rhs_degree=degree, rhs_size=size))
    return cards


def certify_weave(lean, cards):
    def render(body):
        return transfer.render(WEAVE + body)

    body, positives, refuted = "", [], {}
    for c in cards:
        counter = next((word for word in run.words(0, run.BOUND) if c.mismatch(word)), None)
        if counter is None:
            reductions = ", ".join(["wovenPath","rights","downs","area","triangular",
                                    "List.length_cons",*positives])
            body += (f"theorem {c.key} (xs : List Step) : {c.statement} := by\n"
                     "  induction xs with\n  | nil => decide\n"
                     f"  | cons s xs ih => cases s <;> simp only [{reductions}] at ih ⊢ <;> omega\n\n")
            positives.append(c.key)
        else:
            steps = ", ".join({"R":"right","D":"down"}[s] for s in counter)
            prop = re.sub(r"\bxs\b", f"([{steps}] : List Step)", c.statement)
            body += f"theorem {c.key} : ¬ ({prop}) := by decide\n\n"
            refuted[c.key] = counter
    names = [c.key for c in cards]
    if not run.check(lean, "", body, names, render=render):
        raise RuntimeError("fresh weave labels failed Lean adjudication")
    return set(positives), refuted, render(body+"".join(f"#print axioms {name}\n" for name in names))


def select(source, positive):
    """Maximize refuted source claims detected; break ties by length and lexical order."""
    signatures = {c.key: {w: c.mismatch(w) for w in POOL} for c in source}
    if any(any(signatures[key].values()) for key in positive):
        raise ValueError("source probe contradicted an independently verified theorem")
    choices = {}
    for pair in itertools.combinations(POOL, 2):
        choices[pair] = sum(any(signatures[c.key][w] for w in pair)
                            for c in source if c.key not in positive)
    best = min(choices, key=lambda pair: (-choices[pair], sum(map(len,pair)), tuple(sorted(pair))))
    return best, choices


def routed_pair(card):
    """Exploratory rule: reserve mixed examples for quadratic-vs-quadratic laws."""
    return ("DR", "RD") if card.lhs_degree == card.rhs_degree == 2 else FIXED


def order(cards, choose_words):
    # No use of target verdicts here; every policy uses the same degree rule.
    return sorted(cards, key=lambda c: (sum(c.mismatch(w) for w in choose_words(c)),
                   abs(c.lhs_degree-c.rhs_degree), c.rhs_size,
                   hashlib.sha256(c.statement.encode()).hexdigest()))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean", default="lean")
    p.add_argument("--out", type=Path, required=True)
    a = p.parse_args()
    lean = shutil.which(a.lean)
    if not lean:
        p.error("Lean executable not found")
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if not re.search(rf"\bversion {re.escape(run.VERSION)},", version):
        p.error(f"requires Lean {run.VERSION}")
    if rank.digest(transfer.SOURCE) != transfer.SOURCE_SHA:
        raise ValueError("source archive does not match its pinned digest")
    source, train = rank.train_catalog(), json.loads(transfer.SOURCE.read_text())["cold"]
    source_gold = rank.labels_from_file(train, source)
    selected, source_scores = select(source, source_gold)
    catalog = {f:rank.old_catalog(f) for f in transfer.TRANSFORMS} | {
        "framedPath":rank.frame_catalog(), "wovenPath":weave_catalog(),
    }
    panels = {"fixed_two":FIXED, "source_two":selected, "all_four":POOL}
    # Exhaustive alternative pairs are an analysis control, never used to change the policy.
    panels |= {"pair_"+"_".join(pair):pair for pair in source_scores}
    plans = {name:(lambda _card, ws=probes: ws) for name,probes in panels.items()}
    plans["routed_two_exploratory"] = routed_pair
    orders = {name:{family:order(cards, choose) for family,cards in catalog.items()}
              for name,choose in plans.items()}
    # Target verdicts enter only after selecting the source policy and ranking all slates.
    archive = json.loads((rank.ARCHIVE / "run.json").read_text())["families"]
    gold = {}
    for f in transfer.TRANSFORMS:
        cert = rank.ARCHIVE / f"{f}.lean"
        if rank.digest(cert) != archive[f]["certificate_sha256"]:
            raise ValueError("target certificate digest mismatch")
        result = subprocess.run([lean,str(cert)],capture_output=True,text=True,timeout=30)
        if result.returncode or result.stderr.strip() or "sorryAx" in result.stdout:
            raise RuntimeError("target certificate did not recheck")
        gold[f] = rank.labels_from_file(archive[f],catalog[f])
    gold["framedPath"], _, _ = rank.attest_frame(lean,catalog["framedPath"])
    gold["wovenPath"], fresh_refuted, cert = certify_weave(lean,catalog["wovenPath"])
    logs = {}
    for name, by_family in orders.items():
        logs[name] = {"probes":panels.get(name), "families":{}, "archive_yield_at_3":0}
        choose = plans[name]
        for f, cards in by_family.items():
            ids = [c.key for c in cards]
            found = sum(key in gold[f] for key in ids[:3])
            logs[name]["families"][f] = {"total_positive":len(gold[f]),
                "checks":sum(len(choose(c)) for c in cards),
                "word_steps":sum(sum(map(len, choose(c))) for c in cards),
                "ids":ids,"yield_at_3":found}
            if f != "wovenPath":
                logs[name]["archive_yield_at_3"] += found
    report = {"lean":version,"source_sha256":transfer.SOURCE_SHA,
              "selection_score":"number of known false source claims contradicted",
              "offline_source_checks":len(source)*len(POOL),
              "source_false_candidates":len(source)-len(source_gold),
              "source_scores":{" ".join(k):v for k,v in source_scores.items()},
              "routed_status":"exploratory after reviewing fixed-pair outcomes",
              "selected_pair":selected,"query_budget_per_family":3,"panels":logs,
              "fresh_positive":sorted(gold["wovenPath"]),"fresh_refuted":fresh_refuted,
              "fresh_certificate_sha256":hashlib.sha256(cert.encode()).hexdigest()}
    a.out.mkdir(parents=True,exist_ok=False)
    (a.out/"run.json").write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8")
    (a.out/"WeaveCertificates.lean").write_text(cert,encoding="utf-8")
    print("source",selected,source_scores)
    for name,v in logs.items():
        print(name, v["archive_yield_at_3"],v["families"]["wovenPath"]["yield_at_3"])


if __name__ == "__main__":
    main()

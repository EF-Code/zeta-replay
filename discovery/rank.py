"""Matched-budget conjecture ranking using prior Lean-labelled outcomes."""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import re
import shutil
import subprocess
from dataclasses import dataclass
from pathlib import Path
from typing import Callable

from discovery import run, transfer

ROOT = Path(__file__).resolve().parents[1]
ARCHIVE = ROOT / "experiments/cross-family-discovery"
PROBES = {"two": ("D", "R"), "four": ("D", "R", "DR", "RD")}
BUDGETS = (1, 2, 3, 5)
FRAME = """
namespace ZetaDiscovery
open Step
def framedPath (xs : List Step) : List Step := down :: right :: (xs ++ [down])
end ZetaDiscovery
"""
FRAME_RIGHT = {
    "count_right": ("rights xs + 1", lambda s: s.rights + 1),
    "count_down": ("downs xs + 2", lambda s: s.downs + 2),
    "area_linear": ("area xs + rights xs + downs xs + 1",
                     lambda s: s.area + s.rights + s.downs + 1),
    "linear": ("rights xs + downs xs + 1", lambda s: s.rights + s.downs + 1),
    "two_area_linear": ("2 * area xs + rights xs + downs xs + 1",
                    lambda s: 2 * s.area + s.rights + s.downs + 1),
}


@dataclass(frozen=True)
class Card:
    key: str
    statement: str
    mismatch: Callable[[str], bool]
    lhs_degree: int
    rhs_degree: int
    rhs_size: int


def describe(key, statement, mismatch):
    lhs, rhs = re.split(r" [=≤] ", statement, maxsplit=1)
    def degree(s):
        if "area " in s or "rights xs * downs xs" in s:
            return 2
        return int("rights " in s or "downs " in s)
    size = len(re.findall(r"\+|\*|\brights\b|\bdowns\b|\barea\b", rhs))
    return Card(key, statement, mismatch, degree(lhs), degree(rhs), size)


def train_catalog():
    return [describe(c.name, c.statement, lambda w, law=c: not law.evaluate(w)[0])
            for c in run.enumerate_candidates()]


def old_catalog(family):
    def mismatch(law, word):
        a, b = law.values(word)
        return a != b
    return [describe(law.name, law.statement, lambda w, c=law: mismatch(c, w))
            for law in transfer.laws(family)]


def frame_catalog():
    cards = []
    for field in ("rights", "downs", "area"):
        for key, (right, measure) in FRAME_RIGHT.items():
            def mismatch(word, label=field, f=measure):
                return getattr(run.Stats.measure("DR" + word + "D"), label) != f(run.Stats.measure(word))
            cards.append(describe(f"frame_{field}_{key}", f"{field} (framedPath xs) = {right}", mismatch))
    return cards


def attest_frame(lean, cards):
    """Adjudicate the new family in Lean; labels do not enter fitting or ranking."""
    def render(body):
        return transfer.render(FRAME + body)
    body, labels, witnesses = "", set(), {}
    for card in cards:
        counter = next((w for w in run.words(0, run.BOUND) if card.mismatch(w)), None)
        if counter is None:
            body += (f"theorem {card.key} (xs : List Step) : {card.statement} := by\n"
                     "  simp only [framedPath, rights, downs, area, rights_append_step, "
                     "downs_append_step, area_append_step] <;> omega\n\n")
            labels.add(card.key)
        else:
            steps = ", ".join({"R":"right", "D":"down"}[c] for c in counter)
            pred = re.sub(r"\bxs\b", f"([{steps}] : List Step)", card.statement)
            body += f"theorem {card.key} : ¬ ({pred}) := by decide\n\n"
            witnesses[card.key] = counter
    names = [*("ZetaDiscovery."+n for n in transfer.HELPERS), *(c.key for c in cards)]
    if not run.check(lean, "", body, names, render=render):
        raise RuntimeError("independent Lean adjudication failed")
    cert = render(body + "".join(f"#print axioms {n}\n" for n in names))
    return labels, witnesses, cert


def design(card, probes):
    return (1.0, *(float(card.mismatch(w)) for w in probes), float(card.lhs_degree == 2),
            float(card.rhs_degree == 2), abs(card.lhs_degree - card.rhs_degree) / 2,
            min(card.rhs_size, 8) / 8)


def fit(examples, *, steps=400, rate=0.2, reg=0.05):
    w = [0.0] * len(examples[0][0])
    for _ in range(steps):
        g = [0.0] * len(w)
        for x, y in examples:
            z = sum(a*b for a, b in zip(w, x, strict=True))
            residual = 1 / (1 + math.exp(-z)) - y
            for j, feature in enumerate(x):
                g[j] += residual * feature
        for j, value in enumerate(w):
            w[j] -= rate * (g[j] / len(examples) + (reg * value if j else 0))
    return w


def rank(cards, probes, weights):
    xs = {c.key: design(c, probes) for c in cards}
    def miss(c):
        return sum(xs[c.key][1:1+len(probes)])
    def raw(c):
        return sum(a*b for a,b in zip(weights, xs[c.key], strict=True))
    def tie(c):
        return hashlib.sha256(c.statement.encode()).hexdigest()
    return {
        "probe_only": sorted(cards, key=lambda c: (miss(c), tie(c))),
        "degree_rule": sorted(cards, key=lambda c: (miss(c), abs(c.lhs_degree-c.rhs_degree), c.rhs_size, tie(c))),
        "learned": sorted(cards, key=lambda c: (miss(c), -raw(c), tie(c))),
    }


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def labels_from_file(data, expected):
    rows = data["candidates"]
    if {r["id"]:r["statement"] for r in rows} != {c.key:c.statement for c in expected}:
        raise ValueError("label archive and candidate catalog disagree")
    if any(r["status"] == "unresolved" for r in rows):
        raise ValueError("unresolved label archive")
    return {r["id"] for r in rows if r["status"] == "lean_verified"}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean", default="lean")
    p.add_argument("--out", required=True, type=Path)
    args = p.parse_args()
    lean = shutil.which(args.lean)
    if not lean:
        p.error("Lean executable not found")
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if not re.search(rf"\bversion {re.escape(run.VERSION)},", version):
        p.error(f"requires Lean {run.VERSION}")
    catalog = train_catalog()
    if digest(transfer.SOURCE) != transfer.SOURCE_SHA:
        raise ValueError("training archive does not match the pinned input")
    source = json.loads(transfer.SOURCE.read_text())["cold"]
    verified = labels_from_file(source, catalog)
    report = {"lean":version,"training_source_sha256":transfer.SOURCE_SHA,
              "training_examples":len(catalog),"training_positive":len(verified),
              "fit":{"steps":400,"learning_rate":0.2,"l2":0.05},"panels":{}}
    actual = {f:old_catalog(f) for f in transfer.TRANSFORMS} | {"framedPath":frame_catalog()}
    orders = {}
    for panel, probes in PROBES.items():
        w = fit([(design(c, probes), c.key in verified) for c in catalog])
        orders[panel] = {f:rank(book, probes, w) for f, book in actual.items()}
        report["panels"][panel] = {"probes":probes,"weights":w,"families":{}}
    # Load adjudicated labels only after ranks are fixed.
    holdout = json.loads((ARCHIVE / "run.json").read_text())["families"]
    oracle = {}
    for f in transfer.TRANSFORMS:
        cert = ARCHIVE / f"{f}.lean"
        if digest(cert) != holdout[f]["certificate_sha256"]:
            raise ValueError("target certificate digest mismatch")
        proc = subprocess.run([lean, str(cert)], text=True, capture_output=True, timeout=30)
        if proc.returncode or proc.stderr.strip() or "sorryAx" in proc.stdout or re.search(r"\b(?:warning|error):", proc.stdout):
            raise RuntimeError("target certificate did not recheck")
        oracle[f] = labels_from_file(holdout[f], actual[f])
    oracle["framedPath"], witnesses, frame_cert = attest_frame(lean, actual["framedPath"])
    for panel, arms in orders.items():
        out = report["panels"][panel]["families"]
        for f, ordered in arms.items():
            out[f] = {"gold":sorted(oracle[f]),"candidate_count":len(actual[f]),
                      "checks_per_arm":len(actual[f])*len(PROBES[panel]),"rankings":{}}
            for name, order in ordered.items():
                ids = [c.key for c in order]
                out[f]["rankings"][name] = {"ids":ids,"yield": {
                    str(k):sum(key in oracle[f] for key in ids[:k]) for k in BUDGETS}}
    report["fresh_refutations"] = witnesses
    report["fresh_certificate_sha256"] = hashlib.sha256(frame_cert.encode()).hexdigest()
    args.out.mkdir(parents=True, exist_ok=False)
    (args.out/"FrameCertificates.lean").write_text(frame_cert)
    (args.out/"run.json").write_text(json.dumps(report, indent=2)+"\n")
    for panel, row in report["panels"].items():
        for f, summary in row["families"].items():
            print(panel, f, {a:r["yield"] for a,r in summary["rankings"].items()})


if __name__ == "__main__":
    main()

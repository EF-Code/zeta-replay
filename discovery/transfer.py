"""Exhaustive length-matched control for cross-family counterexample reuse."""
from __future__ import annotations

import argparse
import collections
import hashlib
import itertools
import json
import re
import shutil
import statistics
import subprocess
from dataclasses import dataclass
from pathlib import Path

from discovery.run import BOUND, CONTEXT, VERSION, Stats, check, words

ROOT = Path(__file__).resolve().parent
SOURCE = ROOT.parent / "experiments/complement-discovery/run.json"
SOURCE_SHA = "4f898fefa60ebcaddd8112f84c598cad6210d015dbba1d2f7bd1ce65c8aeb90a"
HELPERS = ["rights_append_step", "downs_append_step", "area_append_step"]
SUPPORT = (ROOT / "Transfer.lean").read_text()
TRANSFORMS = {
    "reversePath": lambda w: w[::-1],
    "doubleSteps": lambda w: "".join(c * 2 for c in w),
}
RIGHT = {
    "rights": ("rights xs", lambda x: x.rights),
    "downs": ("downs xs", lambda x: x.downs),
    "area": ("area xs", lambda x: x.area),
    "capacity": ("rights xs * downs xs", lambda x: x.rights * x.downs),
    "two_rights": ("2 * rights xs", lambda x: 2 * x.rights),
    "two_downs": ("2 * downs xs", lambda x: 2 * x.downs),
    "four_area": ("4 * area xs", lambda x: 4 * x.area),
    "four_capacity": ("4 * (rights xs * downs xs)", lambda x: 4 * x.rights * x.downs),
}
LEFT = {
    "rights": ("rights ({f} xs)", lambda a, b: b.rights),
    "downs": ("downs ({f} xs)", lambda a, b: b.downs),
    "area": ("area ({f} xs)", lambda a, b: b.area),
    "area_pair": ("area ({f} xs) + area xs", lambda a, b: b.area + a.area),
}


@dataclass(frozen=True)
class Law:
    family: str
    left: str
    right: str

    @property
    def name(self):
        return f"law_{self.family}_{self.left}_eq_{self.right}"

    @property
    def statement(self):
        return LEFT[self.left][0].format(f=self.family) + " = " + RIGHT[self.right][0]

    def values(self, word):
        before, after = Stats.measure(word), Stats.measure(TRANSFORMS[self.family](word))
        return LEFT[self.left][1](before, after), RIGHT[self.right][1](before)


def laws(family):
    if family == "reversePath":
        pairs = itertools.product(LEFT, ("rights", "downs", "area", "capacity"))
    elif family == "doubleSteps":
        pairs = itertools.product(("rights", "downs", "area"),
                                  ("two_rights", "two_downs", "four_area", "four_capacity"))
    else:
        raise ValueError(family)
    return [Law(family, x, y) for x, y in pairs]


def render(body):
    return (CONTEXT + "\n" + SUPPORT + "\nopen ZetaDiscovery ZetaDiscovery.Step\n"
            "set_option linter.unusedSimpArgs false\n" + body)


def matched_prefixes(priority, domain):
    """Exactly enumerate all ordered, distinct prefixes with matching length slots."""
    if len(priority) != len(set(priority)) or any(w not in domain for w in priority):
        raise ValueError("invalid witness memory")
    bins = collections.Counter(map(len, priority))
    alternatives = [list(itertools.permutations([w for w in domain if len(w) == n], k))
                    for n, k in bins.items()]
    for selected in itertools.product(*alternatives):
        choices = {n: iter(group) for n, group in zip(bins, selected)}
        yield tuple(next(choices[len(w)]) for w in priority)


def screen(law, cases):
    for i, word in enumerate(cases, 1):
        a, b = law.values(word)
        if a != b:
            return {"word": word, "lhs": a, "rhs": b}, i
    return None, len(cases)


def summary(book, domain, prefix):
    ordered = list(dict.fromkeys([*prefix, *domain]))
    rows = []
    for law in book:
        witness, checks = screen(law, ordered)
        rows.append({"id":law.name, "statement":law.statement, "checks":checks, "witness":witness})
    return sum(r["checks"] for r in rows), rows


def proof(law, earlier, induct):
    head = f"theorem {law.name} (xs : List Step) : {law.statement} := by\n"
    if not induct:
        return head + "  rfl\n\n"
    simp = ", ".join([law.family, "rights", "downs", "area", "Nat.succ_mul",
                     "Nat.mul_succ", *HELPERS, *earlier])
    return (head + "  induction xs with\n  | nil => decide\n"
            f"  | cons s xs ih => cases s <;> simp only [{simp}] at ih ⊢ <;> omega\n\n")


def certificate(lean, book, rows):
    proven, disproven, body = [], [], ""
    for law, row in zip(book, rows, strict=True):
        if (w := row["witness"]) is not None:
            steps = ", ".join({"D":"down", "R":"right"}[c] for c in w["word"])
            stmt = re.sub(r"\bxs\b", f"([{steps}] : List Step)", law.statement)
            name = "refute_" + law.name
            body += f"theorem {name} : ¬ ({stmt}) := by decide\n\n"
            disproven.append(name)
            row["status"] = "lean_refuted"
        else:
            row["status"] = "unresolved"
            row["proof_attempts"] = 0
            for strategy in (False, True):
                stmt = proof(law, proven, strategy)
                row["proof_attempts"] += 1
                if check(lean, body, stmt, [law.name], render=render):
                    body += stmt
                    proven.append(law.name)
                    row["status"] = "lean_verified"
                    break
    audits = [*("ZetaDiscovery." + n for n in HELPERS), *proven, *disproven]
    if not check(lean, "", body, audits, render=render):
        raise RuntimeError("certificate failed independent kernel or axiom check")
    return render(body + "".join(f"#print axioms {name}\n" for name in audits)), proven, disproven


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean", default="lean")
    p.add_argument("--out", type=Path, required=True)
    args = p.parse_args()
    lean = shutil.which(args.lean)
    if not lean:
        p.error("Lean executable not found")
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if not re.search(rf"\bversion {re.escape(VERSION)},", version):
        p.error(f"requires Lean {VERSION}")
    seed_bytes = SOURCE.read_bytes()
    if hashlib.sha256(seed_bytes).hexdigest() != SOURCE_SHA:
        raise ValueError("source witness bank differs from the pinned run")
    priority = json.loads(seed_bytes)["cold"]["screen_witnesses"]
    domain = list(words(0, BOUND))
    alternatives = list(matched_prefixes(priority, domain))
    report = {"lean":version, "source_report_sha256":SOURCE_SHA, "source_witnesses":priority,
              "max_length":BOUND, "word_count":len(domain), "families":{}}
    certs = {}
    for family in TRANSFORMS:
        family_laws = laws(family)
        cold, rows = summary(family_laws, domain, [])
        memory, replay = summary(family_laws, domain, priority)
        if [not r["witness"] for r in rows] != [not r["witness"] for r in replay]:
            raise RuntimeError("reordering changed which candidates survived")
        control = [summary(family_laws, domain, prefix)[0] for prefix in alternatives]
        cert, proven, refuted = certificate(lean, family_laws, rows)
        certs[family] = cert
        report["families"][family] = {
            "cold_checks":cold, "memory_checks":memory, "checks_saved":cold-memory,
            "controls": {"count":len(control),"min":min(control),"max":max(control),
                         "median":statistics.median(control),"mean":statistics.mean(control),
                         "strictly_fewer_than_memory":sum(c < memory for c in control),
                         "tied_with_memory":control.count(memory),
                         "prefix_counts":[{"prefix":x,"checks":y} for x,y in zip(alternatives,control)]},
            "proven":proven,"refuted":refuted,"candidates":rows,
            "certificate_sha256":hashlib.sha256(cert.encode()).hexdigest(),
        }
        print(f"{family}: {cold} → {memory} checks; control range {min(control)}–{max(control)}; "
              f"{len(proven)} Lean proofs and {len(refuted)} refutations", flush=True)
    families = list(report["families"].values())
    combined_controls = [
        sum(family["controls"]["prefix_counts"][i]["checks"] for family in families)
        for i in range(len(alternatives))
    ]
    pooled_memory = sum(family["memory_checks"] for family in families)
    report["pooled"] = {
        "cold_checks": sum(family["cold_checks"] for family in families),
        "memory_checks": pooled_memory,
        "control_min": min(combined_controls),
        "control_max": max(combined_controls),
        "control_median": statistics.median(combined_controls),
        "control_strictly_fewer_than_memory": sum(x < pooled_memory for x in combined_controls),
        "control_tied_with_memory": combined_controls.count(pooled_memory),
    }
    args.out.mkdir(parents=True, exist_ok=False)
    for family, cert in certs.items():
        (args.out / f"{family}.lean").write_text(cert, encoding="utf-8")
    (args.out / "run.json").write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()

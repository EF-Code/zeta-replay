"""Compare feedback-selected and fixed Lean practice with equal proof budgets."""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import random
import subprocess
import tempfile

# Statements and finite proposer are fixed independently of experiment outputs.
PRACTICE = {
    "nat": (
        ("(a : Nat) : a + 0 = a", "(a : Nat) : 0 + a = a", "(a : Nat) : a - 0 = a"),
        ("(a b : Nat) (h : a ≤ b) : b - a + a = b",
         "(a b : Nat) (h : a ≤ b) : a + (b - a) = b",
         "(a b : Nat) (h : b ≤ a) : (a - b) + b = a"),
        ("(a b : Nat) (h : a ≤ b + 2) : a - 2 ≤ b",
         "(a b : Nat) (h : a + 3 ≤ b) : 3 ≤ b - a",
         "(a b c : Nat) (h : a ≤ b) (h₂ : b ≤ c) : c - a = (c - b) + (b - a)"),
    ),
    "list": (
        ("(xs : List Nat) : xs ++ [] = xs", "(xs : List Nat) : [] ++ xs = xs",
         "(xs : List Nat) : xs.map id = xs"),
        ("(xs ys : List Nat) : (xs ++ ys).length = xs.length + ys.length",
         "(xs : List Nat) : xs.reverse.length = xs.length",
         "(xs : List Nat) : xs.reverse.reverse = xs"),
        ("(xs ys : List Nat) : (xs ++ ys).reverse = ys.reverse ++ xs.reverse",
         "(xs : List Nat) : (xs.map (· + 1)).reverse = xs.reverse.map (· + 1)",
         "(xs ys : List Nat) : (xs ++ ys).map (· + 1) = xs.map (· + 1) ++ ys.map (· + 1)"),
    ),
    "bool": (
        ("(a : Bool) : (a && true) = a", "(a : Bool) : (false || a) = a",
         "(a : Bool) : !!a = a"),
        ("(a b : Bool) : !(a && b) = (!a || !b)",
         "(a b : Bool) : (a && b) = (b && a)",
         "(a b : Bool) : (a || b) = (b || a)"),
        ("(a b c : Bool) : (a && (b || c)) = ((a && b) || (a && c))",
         "(a b c : Bool) : (a || (b && c)) = ((a || b) && (a || c))",
         "(a b c : Bool) : ((a && b) || (a && c)) = ((b || c) && a)"),
    ),
}
TRANSFER = {
    "nat": (
        "(x y z : Nat) (h : x ≤ y) : x + z ≤ y + z",
        "(x y : Nat) (h : x + 1 ≤ y) : y - x ≠ 0",
        "(x y : Nat) : x - (x + y) = 0",
        "(x y : Nat) : (x + y) - (y + x) = 0",
    ),
    "list": (
        "(xs ys : List Nat) : (xs.reverse ++ ys).length = xs.length + ys.length",
        "(xs ys : List Nat) : (xs.reverse ++ ys.reverse).reverse = ys ++ xs",
        "(xs ys : List Nat) : ((xs ++ ys).map (· * 2)).length = xs.length + ys.length",
        "(xs ys : List Nat) : (xs.map (· + 2) ++ ys.map (· + 2)).reverse = (ys.reverse ++ xs.reverse).map (· + 2)",
    ),
    "bool": (
        "(a b : Bool) : !(a || b) = (!a && !b)",
        "(a b : Bool) : (a || (a && b)) = a",
        "(a b c : Bool) : ((a || b) && (a || c)) = (a || (b && c))",
        "(a b c : Bool) : ((a && b) || (a && c)) = (a && (c || b))",
    ),
}
# Restricted hand-written proposer. No adapter or API calls.
ROUTES = {
    "refl": "rfl",
    "simp": "simp",
    "omega": "omega",
    "list": "simp [List.reverse_append, List.map_append, List.map_reverse]",
    "cases": "try cases a <;> try cases b <;> try cases c <;> decide",
    "grind": "grind",
}
ORDER = tuple(ROUTES)
BUDGET = 2
ROUNDS = 6
SEEDS = tuple(range(6))
AXIOMS = {"propext", "Quot.sound", "Classical.choice"}


def attempt(lean, statement, body):
    source = (
        "import Lean\nset_option maxHeartbeats 20000\n"
        f"theorem trial {statement} := by\n  {body}\n  done\n#print axioms trial\n"
    )
    with tempfile.TemporaryDirectory(prefix="zr-curriculum-") as d:
        p = Path(d) / "Trial.lean"
        p.write_text(source)
        r = subprocess.run([lean, str(p)], text=True, capture_output=True, timeout=15, check=False)
    lines = [(line.strip()) for line in (r.stdout + r.stderr).replace(str(p), "<trial>").splitlines()]
    if r.returncode:
        details = "\n".join(lines)
        if any(s in details for s in ("unexpected token", "Unknown tactic", "Unknown identifier",
                                       "unknown constant", "unknown tactic")):
            raise RuntimeError(details)
        return {"accepted": False, "diagnostic": details}
    if any("uses `sorry`" in x or "error:" in x for x in lines):
        raise RuntimeError(lines)
    audit = next((x for x in lines if x.startswith("'trial' ")), "")
    if "does not depend on any axioms" in audit:
        names = set()
    elif "depends on axioms: [" in audit and audit.endswith("]"):
        names = set(audit.split("[", 1)[1][:-1].split(", "))
    else:
        raise RuntimeError(lines)
    if not names <= AXIOMS:
        raise RuntimeError(f"unexpected proof axioms: {names}")
    return {"accepted": True, "axioms": sorted(names)}


def curriculum(matrix, seed, adaptive):
    prior = list(ORDER)
    random.Random(seed).shuffle(prior)
    rank = {route: i for i, route in enumerate(prior)}
    history, rankings = {}, {}
    for family, ladder in PRACTICE.items():
        wins = dict.fromkeys(ORDER, 0)
        tried = dict.fromkeys(ORDER, 0)
        visits = [0, 0, 0]
        level = 1

        def ranked():
            return sorted(ORDER, key=lambda r: (-(wins[r] + 1) / (tried[r] + 2), rank[r]))

        for t in range(ROUNDS):
            if not adaptive:
                level = (1, 0, 2, 1, 0, 2)[t]
            i = visits[level] % len(ladder[level])
            visits[level] += 1
            statement = ladder[level][i]
            # Reserve one slot for deterministic exploration; both arms use it.
            first = ranked()[0]
            explore = next(r for r in sorted(ORDER, key=lambda r: (tried[r], rank[r])) if r != first)
            choices = (first, explore)
            outcomes = [matrix[(statement, r)]["accepted"] for r in choices]
            for r, ok in zip(choices, outcomes, strict=True):
                wins[r] += ok
                tried[r] += 1
            history.setdefault(family, []).append(dict(level=level, variant=i, routes=choices, outcomes=outcomes))
            if adaptive:
                level = min(2, max(0, level + (1 if all(outcomes) else -1 if not any(outcomes) else 0)))
        rankings[family] = ranked()[:BUDGET]
    return history, rankings


def run(lean):
    practice = [g for ladder in PRACTICE.values() for tier in ladder for g in tier]
    heldout = [g for goals in TRANSFER.values() for g in goals]
    if len(set(practice + heldout)) != len(practice + heldout):
        raise ValueError("exact repeated goals across manifest")
    manifest = json.dumps(dict(practice=PRACTICE, transfer=TRANSFER, routes=ROUTES), sort_keys=True)
    jobs = [(g, r) for g in practice for r in ROUTES]
    with ThreadPoolExecutor(4) as pool:
        checked = list(pool.map(lambda pair: attempt(lean, pair[0], ROUTES[pair[1]]), jobs))
        matrix = dict(zip(jobs, checked, strict=True))
        # Freeze all scheduler results before any transfer evaluation.
        plans = {str(s): {a: curriculum(matrix, s, a == "adaptive") for a in ("fixed", "adaptive")}
                 for s in SEEDS}
        test_matrix = {}
        for s in plans.values():
            for _, rankings in s.values():
                for family, goals in TRANSFER.items():
                    for g in goals:
                        for r in rankings[family]:
                            test_matrix[(g, r)] = None
        tested = pool.map(lambda pair: attempt(lean, pair[0], ROUTES[pair[1]]), test_matrix)
        test_matrix = dict(zip(test_matrix, tested, strict=True))
        # Separate viability pass, never fed to either arm.
        controls = dict(zip(heldout, pool.map(
            lambda g: attempt(lean, g, "first | (omega; done) | (simp_all [List.reverse_append, List.map_append, List.map_reverse]; done) | (grind; done) | (" + ROUTES["cases"] + ")"),
            heldout), strict=True))
    results = {}
    for seed, arms in plans.items():
        results[seed] = {}
        for name, (trace, rankings) in arms.items():
            transfer = {family: [{"goal": g, "routes": {r: test_matrix[(g, r)]
                        for r in rankings[family]}} for g in goals] for family, goals in TRANSFER.items()}
            results[seed][name] = dict(practice_trace=trace, transfer=transfer)
    return dict(protocol="frozen-symbolic-curriculum-v1", manifest=json.loads(manifest),
                manifest_sha256=hashlib.sha256(manifest.encode()).hexdigest(),
                lean_version=subprocess.check_output([lean, "--version"], text=True).strip(),
                practice_attempts_per_arm=len(PRACTICE) * ROUNDS * BUDGET,
                transfer_attempts_per_arm=len(heldout) * BUDGET, controls=controls, results=results)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean", required=True)
    p.add_argument("--out", type=Path, required=True)
    a = p.parse_args()
    a.out.write_text(json.dumps(run(a.lean), indent=2) + "\n")


if __name__ == "__main__":
    main()

from __future__ import annotations
"""Frozen toy Lean core diagnostic-routing ablation; no model or Mathlib."""
import argparse, concurrent.futures, hashlib, itertools, json, math, os, re, subprocess, tempfile, time
from pathlib import Path

CANDIDATES = {
    "symmetry": "exact h.symm",
    "left": "exact h.1",
    "right": "exact h.2",
    "apply": "apply h <;> assumption",
    "rewrite_reverse": "rw [← h]; assumption",
    "rewrite_forward": "rw [h]; assumption",
}
GENERIC = "first | assumption | rfl | solve_by_elim | simp_all | omega | grind"
# All statements are fixed here, before inspecting held results. Each initial
# proof is deliberately imperfect; the pilot asks about repairing it, not generating it.
CALIBRATION = [
    ("c-eq", "symmetry", "(a b : Bool) (h : a = b) : b = a", "exact h", True),
    ("c-proj", "projection", "(P Q R : Prop) (h : P ∧ (Q ∧ R)) : P", "exact h", True),
    ("c-imp", "application", "(P Q R : Prop) (h : P → Q ∧ R) (hp : P) : Q ∧ R", "exact h", True),
    ("c-rw", "rewrite", "(P : Bool → Prop) (a b : Bool) (h : a = b) (hp : P a) : P b", "rw [h]; assumption", True),
]
HELD = [
    ("eq-01", "symmetry", "(α : Type) (x y : α) (h : x = y) : y = x", "exact h", True),
    ("eq-02", "symmetry", "(a b : Nat) (h : a + 1 = b + 1) : b + 1 = a + 1", "exact h", True),
    ("eq-03", "symmetry", "(α : Type) (xs ys : List α) (h : xs ++ ys = ys ++ xs) : ys ++ xs = xs ++ ys", "exact h", True),
    ("eq-04", "symmetry", "(α β : Type) (f : α → β) (x y : α) (h : f x = f y) : f y = f x", "exact h", True),
    ("proj-01", "projection", "(P Q : Prop) (h : P ∧ Q) : P", "exact h", True),
    ("proj-02", "projection", "(a b : Nat) (h : a ≤ b ∧ a ≠ b) : a ≠ b", "exact h", True),
    ("proj-03", "projection", "(P Q R : Prop) (h : (P ∧ Q) ∧ R) : P ∧ Q", "exact h", True),
    ("proj-04", "projection", "(α : Type) (xs ys : List α) (h : xs = ys ∧ xs.reverse = ys.reverse) : xs.reverse = ys.reverse", "exact h", True),
    ("apply-01", "application", "(P Q : Prop) (h : P → Q) (hp : P) : Q", "exact h", True),
    ("apply-02", "application", "(P Q R : Prop) (h : P → Q → R) (hp : P) (hq : Q) : R", "exact h", True),
    ("apply-03", "application", "(P Q : Nat → Prop) (h : ∀ n, P n → Q n) (n : Nat) (hp : P n) : Q n", "exact h", True),
    ("apply-04", "application", "(α : Type) (P Q : α → Prop) (h : ∀ x, P x → Q x) (x : α) (hp : P x) : Q x", "exact h", True),
    ("rw-01", "rewrite", "(α : Type) (P : α → Prop) (x y : α) (h : x = y) (hp : P x) : P y", "rw [h]; assumption", True),
    ("rw-02", "rewrite", "(P : Nat → Prop) (a b : Nat) (h : a + 1 = b + 1) (hp : P (a + 1)) : P (b + 1)", "rw [h]; assumption", True),
    ("rw-03", "rewrite", "(α : Type) (P : List α → Prop) (xs ys : List α) (h : xs = ys) (hp : P xs.reverse) : P ys.reverse", "rw [h]; assumption", True),
    ("rw-04", "rewrite", "(α β : Type) (f : α → β) (P : β → Prop) (x y : α) (h : x = y) (hp : P (f x)) : P (f y)", "rw [h]; assumption", True),
    # Explicit false controls: a third element or proposition can be distinct,
    # or a needed premise can be false. No contradiction is assumed.
    ("neg-01", "symmetry", "(α : Type) (x y z : α) (h : x = y) : z = x", "exact h", False),
    ("neg-02", "symmetry", "(a b c : Nat) (h : a = b) : c = b", "exact h", False),
    ("neg-03", "projection", "(P Q R : Prop) (h : P ∧ Q) : R", "exact h", False),
    ("neg-04", "projection", "(P Q : Prop) (h : P ∧ Q) : False", "exact h", False),
    ("neg-05", "application", "(P Q : Prop) (h : P → Q) : Q", "exact h", False),
    ("neg-06", "application", "(P Q R : Prop) (h : P → Q → R) (hp : P) : R", "exact h", False),
    ("neg-07", "rewrite", "(α : Type) (P : α → Prop) (x y z : α) (h : x = y) (hp : P x) : P z", "rw [h]; assumption", False),
    ("neg-08", "rewrite", "(P : Nat → Prop) (a b : Nat) (h : a = b) (hp : P a) : P (b + 1)", "rw [h]; assumption", False),
]
# Countermodels are independently stated in the report; these are only labels,
# not supplied to ranking or proof-generation functions.

def source(statement: str, tactic: str) -> str:
    # Immutable theorem signature, fixed prelude, and fixed safe tactic slate.
    # The completion is never free-form model text or a diagnostic executed as code.
    return ("import Lean\nset_option maxHeartbeats 50000\n"
            "theorem zr_case " + statement + " := by\n  " + tactic
            + "\n#print axioms zr_case\n")

def verify(lean: Path, statement: str, tactic: str) -> dict:
    begin = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="zr-") as d:
        path = Path(d)/"Case.lean"
        path.write_text(source(statement, tactic))
        try:
            p = subprocess.run([str(lean), str(path)], capture_output=True, text=True, timeout=15)
            out = p.stdout + p.stderr
            diagnostic = out.replace(str(path), "<case>")
            accepted = (p.returncode == 0 and "sorryAx" not in out
                        and "declaration uses 'sorry'" not in out
                        and ("depends on axioms: [" in out or "does not depend on any axioms" in out))
            if accepted and "depends on axioms: [" in out:
                m = re.search(r"depends on axioms: \[([^\]]*)\]", out)
                accepted = bool(m and set(x.strip() for x in m.group(1).split(",")) <= {"propext", "Classical.choice", "Quot.sound"})
            return {"accepted": accepted, "code": p.returncode,
                    "diagnostic": diagnostic, "seconds": round(time.monotonic()-begin, 6)}
        except subprocess.TimeoutExpired:
            return {"accepted": False, "code": None, "diagnostic": "timeout", "seconds": round(time.monotonic()-begin, 6)}

def canonical_rows(rows):
    return json.dumps(rows, ensure_ascii=False, separators=(",", ":"), sort_keys=True)

def digest(s):
    return hashlib.sha256(s.encode()).hexdigest()

def main():
    p = argparse.ArgumentParser()
    p.add_argument("--lean", required=True, type=Path)
    p.add_argument("--out", required=True, type=Path)
    p.add_argument("--calibration", action="store_true")
    args = p.parse_args()
    assert str(args.lean).startswith("/")
    if args.calibration:
        data = [{"case": cid, "family": family, "statement": stmt,
                 "candidate": first, "initial": verify(args.lean, stmt, first)}
                for cid,family,stmt,first,_ in CALIBRATION]
        args.out.write_text(json.dumps(data, ensure_ascii=False, indent=2)+"\n")
        print("held_sha256", digest(canonical_rows(HELD)))
        return
    from rank import run
    run(args.lean,args.out)
if __name__ == "__main__":
    main()

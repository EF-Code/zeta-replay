# Conjecture triage with separate proof and novelty verdicts

A deterministic analogue of the propose, critique, and verify workflow in
[Claude Conjectures](https://www.anthropic.com/conjectures). This experiment
generates arithmetic statements, looks for counterexamples and attempts formal
proofs. No model was called, the adapter stayed frozen, and nothing here is
claimed as a mathematical discovery.

## Round 1: evidence from a small search can be misleading

The fixed generator samples 12 constants for each of six diagonal square or
cubic families, selected by a documented hash order. An equation not observed
on the box [-2, 2]² becomes a **candidate** for universal nonrepresentability
over the integers. The list is archived before Lean attempts. It is a
constructed cohort, not a general theorem-proving benchmark.

On the 72 candidates, Lean certified **45 true claims** with a modular
obstruction, certified **19 refutations** by checking exact witnesses from
[-20, 20]², and left **8 unresolved**. `grind` alone solved zero. These are
separate proof paths, not an equal-compute comparison: the modular arm searches
several finite residue tables before one Lean proof check. A refutation is a
proof of the negation of the **same** proposed statement. An admission canary
was rejected. The runner records failure and leaves it unresolved rather than
treating absence of a witness or a modulus as evidence of truth.

## Round 2: certify a bound before exhausting it

When a positive quadratic form has no modular obstruction, nonnegativity
bounds each variable in terms of the target constant. The new route derives
that bound in Lean and checks the resulting table inside the kernel. It
closed all three unresolved quadratic cases in the original panel. It does
not apply to signed cubic forms, where large terms can cancel.

On 48 more cases from the same quadratic families but a disjoint constant
range (151–300 rather than 12–150), the existing policy yielded 28 proofs,
15 refutations and 5 unresolved. The box route proved all five residuals,
ending at **33 proofs, 15 refutations, and zero unresolved**. The false box
control was rejected. This is within-family transfer across constants, not
evidence of performance on unseen theorem families.

## Exploratory follow-up: wider cubic residue search

Extending the ordinary modulus ceiling from 31 to 256 on the five remaining
original cubic cases produced three further Lean proofs: first obstructions
at 49, 49, and 64. No refutations appeared in the expanded [-1000, 1000]²
search. The remaining two have no certificate from these bounded searches;
this is not a claim about their truth. The follow-up reused known residuals
and is not part of either frozen score.

## Separate novelty check

The sum-of-two-squares family is already characterized in
[Mathlib's sum-of-two-squares development](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/SumTwoSquares).
Proofs in that family are instances of known mathematics. For the remaining
generated classes we make no novelty claim: independently compiling a proof
establishes the statement in the formal setting, not priority or significance.

## Replay

From the repository root with Lean 4.36.0, run:
```sh
python -m discovery.conjecture_triage --out /tmp/triage --freeze
python -m discovery.conjecture_triage --out /tmp/triage
python -m discovery.quadratic_box --out /tmp/triage --freeze
python -m discovery.quadratic_box --out /tmp/triage
lean /tmp/triage/Certificates.lean
lean /tmp/triage/QuadraticCertificates.lean
python -m discovery.cubic_escalation --out /tmp/triage
lean /tmp/triage/CubicCertificates.lean
```

The archive records candidate manifests, outcomes and full replayable proof
sources. The verifier permits only the project's standard logical axioms.

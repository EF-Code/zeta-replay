# Bounded forward lemma application

A supplied declaration can establish an intermediate fact rather than match
the goal. This arm tries up to four closed specializations using only the
current local context and typeclass synthesis. For each one it tries direct
application, both directions of equivalences and rewrites, and decomposition
of conjunctions or existential witnesses. The following tactic is bounded by
128 search states per candidate search, 40 inspected locals per argument and
eight matching alternatives, and 12 lemma binders. The original Lean
heartbeat and wall-clock limits apply to the whole arm. No model or weights
were used.

## Results

| Cohort | Ordinary application | Supplied lemma, directed | Supplied lemma, forward |
|---|---:|---:|---:|
| 13 previously screened residual goals (development) | 0/13 | 1/13 | 3/13 |
| Six disjoint ProofNet statements | 0/6 | 2/6 | 1/6 |

On development goals, forward application retained ProofNet 352 and added
ProofNet 17 (reusing a scalar witness from the supplied uniqueness lemma)
and ProofNet 184 (group conjugation). The same forward path given the
irrelevant closed fact `True.intro` did not solve any of the three.
ProofNet 17 was a worked development example, not fresh transfer.

The held-out statements and named declarations were fixed before scoring.
They are a six-case, statement-selected subset from the hash-stratified
candidate pool, disjoint from the earlier 36. All six elaborated and all six
named declarations were available. The two supplied-lemma arms both solved
ProofNet 185 (center of a product). Directed application alone also solved
ProofNet 169 (composition of uniformly continuous functions). On that
failure, `zr_forward` could not produce even candidate zero, while
goal-directed application instantiated the same lemma successfully.
These controls measure application with supplied declarations, not
retrieval, full benchmark accuracy, or model transfer.

Keep directed application as the default. Evaluate a fallback that splits
the original budget between both strategies on a larger fresh cohort before
adopting it. A union of two independently budgeted proof sets is not a
matched-budget result.

## Reproduction

Use the same pinned ProofNet, Mathlib, Lean 4.34.0 and `LEAN_PATH` described
in [the original diagnostic](../textbook-transfer/README.md). From the root
of this repository:

```sh
python -m discovery.textbook_transfer --lean "$LEAN" --proofnet "$PROOFNET" \
  --out /tmp/zeta-forward-dev --forward \
  --reuse-cohort experiments/textbook-transfer/cohort.json \
  --hints experiments/textbook-transfer/hints.json

python -m discovery.textbook_forward_holdout --lean "$LEAN" --proofnet "$PROOFNET" \
  --out /tmp/zeta-forward-holdout
```

Successful outcomes include the compiled proof scripts and allowed axiom
lists. The development controls substitute `True.intro` when calling
`render_forward` on ProofNet 17, 184 and 352. No admissions were counted.

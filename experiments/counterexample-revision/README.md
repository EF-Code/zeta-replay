# Counterexample-guided revision: an all-counts law

The [quadratic probe experiment](../quadratic-probes) produced a
plausible-looking but false formula for tripling a path. This experiment
compares two repairs: widen the fixed-count grammar or let the
coefficients vary with the number of copies. It reproduces and
Lean-checks the old tripled-path counterexample before either repair.

| Repair | Lean adjudication budget | Result |
|---|---:|---|
| Wider fixed grammar | 2 | One certificate for three copies and one for four |
| Parameterized revision | 2 | One checked refutation, then one induction proof for all natural copy counts |

The parameterized proposer gets observed areas of concrete repeated
paths, not the answer formula. It first fits each coefficient from
the zero- and one-copy cases. The resulting linear candidate predicts
zero area for two copies of DR; the actual area is one. Lean checks
that refutation. Adding the two-copy observations gives a nonzero
second finite difference in the mixed right-count times down-count
coefficient. The generated law also matches the three-copy evidence
before the induction check.

Lean proves that repeating an arbitrary path `n` times gives

```
n × original area + pairs(n) × right count × down count
```

where `pairs(0) = 0` and `pairs(n+1) = pairs(n) + n`. This counts
each ordered pair of distinct copies with the earlier copy first.
The induction prover uses a fixed append-area lemma and the count
of right steps in a repeated path. The numerical proposer does not
read those lemmas. It uses a declared degree-two finite-difference
basis; this is structured synthesis, not unrestricted invention.

## What the comparison establishes

Both lanes have two new Lean adjudications. The reproduced prior
refutation, final artifact audit and checks of the already proved
general theorem at counts 5, 7, 9, and 12 are reported separately.
The new counts were not used to generate either lane's hypotheses.
The fixed grammar makes no prediction for unproved copy counts
under its query budget; it is not scored as giving wrong answers.
This is a coverage comparison at a matched adjudication count,
not a matched wall-clock or target-observation comparison.

The hypothesis revision generalized in this task, rather than merely
refitting the three-copy case. It rediscovered a known combinatorial
identity within a deliberately chosen grammar. No neural weights
were used or updated.

```sh
python -m discovery.revise --lean lean --out revision-run
lean revision-run/Certificates.lean
```

Use Lean 4.36.0. The [run log](run.json) records the raw fixture
observations, finite-difference coefficients, counterexamples and
adjudication counts. The [certificate](Certificates.lean) contains
the refutations, fixed-count proofs, universal proof and new-count
specializations.

# Quadratic conjectures and order-aware probes

The [affine diagnosis](../area-probe-diagnosis) identified a
three-coefficient grammar with the empty path, D, and R. This pilot
extends the candidate formula to seven terms: original area, right
count squared, right count times down count, down count squared,
right count, down count, and a constant. The declared coefficient
bounds yield **972 candidates**. The ranker selects the simplest
compatible formula; it makes at most one Lean proof or refutation
query per transformation and panel. There is no neural model or
training in this experiment.

| Fixed probes | Distinct signatures | Proved on four in-grammar cases |
|---|---:|---:|
| Empty, D, R | 48/972 | 0/4 |
| Above plus DD, RR, DR | 324/972 | 3/4 |
| Above plus RD | 972/972 | 4/4 |

The first six probes never have positive original area. They cannot
identify its coefficient. DR and RD have the same step counts, but
only RD contains a right-before-down pair. Adding RD isolates that
coefficient. Lean proves identification from these seven observations
for arbitrary natural coefficients, not just the 972-candidate box.

The four independently certified identities concern repeating a path,
appending its reversal, and concatenating it before or after its
complement. For example, the area of a repeated path is twice its
original area plus the product of its right and down step counts.
These are mathematical rediscoveries.

## Scope and adaptive screening

Tripling the entire path requires coefficients of three on original
area and on the mixed right–down term. The grammar caps those
coefficients at two. The full probe set found no compatible formula,
and Lean separately proved the true identity. This control
distinguishes lack of evidence from a missing expression in the
grammar.

An exploratory adaptive policy selected the next word of length at
most three to minimize the largest remaining candidate bucket,
breaking ties by the sum of squared bucket sizes, word length, then
lexicographic order. It found all four in-grammar identities after
three target observations each, versus seven for the fixed basis.
But it also produced a **single wrong candidate** for the out-of-grammar
control after three observations. Lean refuted that candidate at R.
Early uniqueness is not a proof or a scope check.

The adaptive selection scored over 15,000 candidate–word predictions
per target. It used fewer observations in this pilot, not necessarily
less compute. The seven-word basis is the safer default when this
grammar is the stated scope; an adaptive system should preserve
verification and retain checked counterexamples for subsequent search.

```sh
python -m discovery.quadratic --lean lean --out quadratic-run
lean quadratic-run/Certificates.lean
```

Use Lean 4.36.0. See the [full probe and candidate log](run.json)
and [Lean proofs and refutations](Certificates.lean).

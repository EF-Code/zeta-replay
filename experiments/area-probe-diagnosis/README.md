# Area-probe diagnosis: change the evidence, not the weights

The [scaling experiment](../scaled-recursive-weights) ended at 13/18 for
each checkpoint. Every miss was an area conjecture. This run changes
only the area probes. It reuses the identical three checkpoints,
candidate grammar, ranking rule and one-candidate-per-property proof
budget. It reproduces all archived shortlist IDs and Lean verdicts
before interpreting the intervention. Two new path transformations
provide a small separate check within the same grammar.

## Cause

The candidate formula is `area(xs) + a·rights(xs) + b·downs(xs) + c`.
Subtracting the known original area gives the probe equation. Both
`DR` and `RD` give the same equation: `a + b + c`. Their areas
differ, but that known difference cancels. Across the 325 area
formulas in the grammar, these two probes produce only 21 distinct
signatures; the largest tie contains 25 formulas.

| Area probes | Comparisons per candidate | Input steps | Distinct signatures | Archived (all arms) | Fresh (incumbent / small / wide) |
|---|---:|---:|---:|---:|---:|
| `DR, RD` | 2 | 4 | 21/325 | 13/18 | 4/6, 4/6, 4/6 |
| `D, RRR` | 2 | 4 | 245/325 | 17/18 | 5/6, 5/6, 4/6 |
| empty, `D, R` | 3 | 2 | 325/325 | 18/18 | 6/6, 6/6, 6/6 |
| empty, `RRRRRD` | 2 | 6 | 325/325 | 18/18 | 6/6, 6/6, 6/6 |

The matched-cost `D, RRR` pair was selected by enumerating all
unordered two-probe count-vector pairs with four input steps in
total, maximizing distinct signatures and then minimizing the largest
tie. This optimization uses only the coefficient box, not any target
labels. Comparisons and input steps are cost proxies, not runtime.

The three-probe basis measures `c`, `b+c`, and `a+c`. The packed
two-probe alternative measures `c` and `5a+b+c`; since
`0 ≤ b ≤ 4`, the latter separates the two coefficients. Lean proves
both identification results and also checks the packed scheme's
failure once `b=5` is allowed. The proof always remains the final
validity test.

## Interpretation

Changing probes, without training, removed all observed errors in
this small grammar. More width did not compensate for insufficient
information in the original tests. This is not a result about generic
theorem proving or a checkpoint promotion: the archived evaluation
is diagnostic and the fresh check has only two transformations. For
this grammar, prefer the direct three-probe basis unless probe count
is the primary constraint; its argument does not depend on the
coefficient bound.

```sh
python -m discovery.diagnose_probes --lean lean --out diagnosis-run
lean diagnosis-run/Certificates.lean
```

Use Lean 4.36.0. See the [frozen checkpoint digests and outcomes](run.json)
and the [identification lemmas and adjudicated claims](Certificates.lean).

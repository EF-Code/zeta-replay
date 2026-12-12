# Probe only when surviving formulas disagree

The [harder weight holdout](../harder-weight-holdout) showed a gain
from changing weights, plus a regression on one length group.
Both checkpoints ranked among formulas that the D and RRR probes
could not distinguish. This test changes the observation policy,
not weights or the Lean prover.

Begin with D and RRR. If exactly one compatible affine formula
remains, keep it. If several survive, observe the empty path,
which directly gives the constant term. If the new observation
does not leave exactly one formula, abstain. Lean proves that the
three observations identify the coefficients and independently
certifies each selected formula on this suite.

| Cases | Fixed two, incumbent | Fixed two, updated | Ambiguity-gated | Extra probe used |
|---|---:|---:|---:|---:|
| Archived weight holdout | 37/60 | 45/60 | 60/60 | 57/60 |
| Fresh, disjoint response signatures | 14/24 | 21/24 | 24/24 | 23/24 |

Both frozen rankings and Lean verdicts reproduce exactly on the
archived split. The fresh set uses four new prefix/suffix length
groups. The gated policy restores the losses and does not use
a weight-based tie-break.

## Cost and scope

The trigger fired on 80 of 84 cases. This saved only four target
observations relative to always observing the empty path: 248
versus 252. Both have 336 total input path steps because the
extra observation is the empty path. These are logical counts,
not measured runtimes.

A separate fixed two-observation control packs the coefficients
into the empty path and a word with seven right steps followed
by one down step. Given the constant, the latter yields
`7 × a + b`; the declared bound `b ≤ 6` makes the integer
quotient and remainder unique. Lean checks this bounded
identification result. Packed and always-third policies chose
exactly the same formulas as the gate on all 84 cases. Packed
used 168 observations but 672 total input steps. Which is cheaper
depends on the cost of calling the oracle versus processing a
longer path.

These results are confined to the stated affine grammar and do
not establish an adaptive advantage for harder theorem families.
There was no training or checkpoint promotion.

```sh
python -m discovery.ambiguity --lean lean --out ambiguity-run
lean ambiguity-run/Certificates.lean
```

Use Lean 4.36.0. The [run log](run.json) records every bucket size,
trigger, checkpoint comparison, and proof verdict. The
[certificate](Certificates.lean) contains the identification lemmas
and the accepted claims and refutations.

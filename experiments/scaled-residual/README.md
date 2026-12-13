# Larger residual evaluation

**Result: no incremental win for staged retrieval in either cohort.**
We retained the policies from the small pilot without changing weights
or modifying the proof search. A larger source pool still yielded only
eight goals that resisted the shared tactics.

| Cohort | Source ranges | Eligible | Shared passes | Residual | Direct | Decomposed | Retrieved |
|---|---:|---:|---:|---:|---:|---:|---:|
| [Primary](main/) | 137 | 90 | 86 | 4 | 4/4 | 4/4 | 4/4 |
| [Supplemental stress](stress/) | 57 | 37 | 33 | 4 | 1/4 | 1/4 | 1/4 |

The counts are source ranges, not distinct propositions. One arithmetic
statement repeats across cohorts, and both copies passed the shared
baseline, so the 127 eligible ranges contain 126 exactly distinct
statements by the recorded hashes. No residual rows overlap. The 67
context-elaboration exclusions are logged and not scored as prover
failures. The fixed residual manifests were written before trying the
candidate policies, separately for each run.

The same five residual goals passed in all three arms, across
arithmetic, collections and logic; the two remaining machine-integer
goals and one array goal failed in every arm. [Post-run Lean checks](stress/Diagnosis.lean)
show why: the two machine-integer comparisons use a specialized
`int_toBitVec_meta` simplifier with a machine-width hypothesis, and the
closed array fact passes `decide +kernel` even though ordinary `decide`
gets stuck. These are diagnostic proofs, not points awarded to any arm.
No native or custom axioms were admitted.

The upshot is not that the original bit-vector gain was spurious:
that gain was local to the proof strategy demonstrated there. In this
sample, direct library search is the simpler policy with the same score.
The next evaluation should require a minimum number of residuals per
family, include kernel decision procedures in the baseline, and draw
from a more difficult independently authored corpus instead of adding
more tactic regressions.

## Reproduction

Original statements are from [Lean's Apache-2.0 test suite](https://github.com/leanprover/lean4/tree/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/tests/elab).
See the [protocol](../../docs/scaled-residual-protocol.md), [primary pool](../../discovery/scale_residual/pool.json),
and [stress pool](../../discovery/scale_residual/stress.json).

```sh
git clone --depth 1 --branch v4.36.0 https://github.com/leanprover/lean4.git /tmp/lean4-src
python -m discovery.residual_scale --lean lean --sources /tmp/lean4-src --out /tmp/zr-large
python -m discovery.residual_scale --lean lean --sources /tmp/lean4-src --pool discovery/scale_residual/stress.json --out /tmp/zr-stress
lean experiments/scaled-residual/stress/Diagnosis.lean
```

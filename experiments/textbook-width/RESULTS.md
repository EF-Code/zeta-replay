# Textbook transfer and exact ranking cost

## Frozen proof baseline

Four matched arms on 14 previously unscored ProofNet-Verified goals. The
planned Axler case did not pass statement screening; it was not replaced.
There were no model loads, training updates, oracle lemmas or example proofs.
Every reported proof passed both Lean and the dependency audit.

| Explicit hypotheses from retrieval | Proved | Heartbeat budget | Rejected | Wall timeout |
|---:|---:|---:|---:|---:|
| 0 | 0 | 1 | 13 | 0 |
| 1 | 1 | 2 | 11 | 0 |
| 3 | 1 | 2 | 11 | 0 |
| 6 | 0 | 5 | 9 | 0 |

The one- and three-hint arms proved the same Artin ideal-product/infimum
case, using a retrieved premise. The six-hint arm hit the heartbeat cap
on that case. The gain from six hints on earlier core-Lean cohorts did
not transfer to this textbook solver. This result alone cannot say
whether a useful theorem was absent or the application/closure engine
could not use it.

## Exact bounded ranking

The optimized ranker maintains only the best six entries. It avoids
extracting all context features for candidates that cannot reach that
prefix even under the largest possible context bonus. The earlier
ranker computes every candidate's full score and sorts the result.
Both use the same score and tie order.

All 14 ordered shortlists matched the recorded baseline. Ranking
heartbeats summed to 830,950,389 for the reference and 352,868,251 for
the optimized ranker: a **57.5% pooled reduction**. The median reduction
was 56.8%; 13 of 14 goals were cheaper. The cheapest case rose slightly
from 3,724 to 3,740 raw heartbeats. Three direct paired ranking probes
also preserved all names and reduced raw ranking heartbeats by 40.1%,
58.9% and 61.3%. These are ranking costs, not whole-proof latency.

The key follow-up is an oracle-versus-retrieval test on unsolved goals:
offer independently validated lemmas to the same closer at the same
budget. Only that comparison can separate what the ranker never finds
from what search does not know how to apply.

See `frozen.json`, `results.json`, `summary.json`, `ranking-summary.json`
and the raw paired and bounded-ranking files in this directory.

## Follow-up proof diagnostics

- The optimized width-six ranker preserved the rankings but did not
  recover a proof on any of the three selected budget misses (191, 227,
  and 61). Both versions exhausted the same proof heartbeat limit.
- Native Lean `intros; exact?` solved **2/14** at the same publicized
  per-goal limits: the earlier Artin exercise and one additional Munkres
  exercise (296). This arm was chosen after the baseline, so the result
  is exploratory rather than a prospective gain. Its accepted proofs
  apply existing Mathlib lemmas; neither is a new theorem.
- On 296, `exact?` found `isClosed_le`, which was absent from the six
  retrieved premises. Supplying only that name to the unchanged
  ZetaReplay search (`intros; zr_search isClosed_le`) gave an audited
  proof that used the supplied lemma. This isolates retrieval as the
  blocker on **this case**, not across the other failures.

The next prospective comparison should freeze a new cohort before
scoring and compare the strongest incumbent (`exact?`) with a bounded
portfolio that falls back to shape-aware retrieval and directed proof
search. Keep the total budget fixed and report paired proof gains and
losses. Weight updates are not indicated by these diagnostics.

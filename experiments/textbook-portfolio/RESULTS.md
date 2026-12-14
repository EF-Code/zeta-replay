# Portfolio result

All 27 scheduled attempts completed on the nine prospectively selected
textbook goals. The source filter excluded 181 previously seen or
screened cases and enforced the documented same-exercise and lexical
overlap rules. No family quota was missed.

| Solver | Lean-accepted | Heartbeat cap | Rejected | Wall timeout |
|---|---:|---:|---:|---:|
| Native exact | 0/9 | 0 | 9 | 0 |
| Ranked, one premise | 0/9 | 1 | 8 | 0 |
| Bounded portfolio | 0/9 | 1 | 8 | 0 |

The two indexed arms hit the heartbeat limit on the same Munkres problem
(295); the remaining arms ended without a proof. The portfolio neither
gained nor lost a proof relative to either comparator. The earlier
ranking-cost improvement remains valid, but composing these solvers did
not turn it into increased proof coverage.

As a positive control, the same portfolio (with the same cap and imports)
reproved both known exact-search textbook wins, 191 and 296, through its
native phase. These controls are excluded from the nine-goal benchmark.
The standalone Lean fixtures also verified that the native success path
closes a goal and a failed tightly capped search preserves the original
goal and hypotheses.

A useful next test is a held-out set with independent, kernel-verified
one- and two-lemma proof skeletons, evaluated only as oracle inputs in
separate arms. That distinguishes failure to retrieve or compose suitable
lemmas from failure to apply them. Simply widening or recombining the
existing one-step searches did not help on this slice.

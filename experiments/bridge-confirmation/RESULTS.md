# Independent confirmation of width-six Lean retrieval

Lean accepted all 24 authored reference proofs before retrieval. The
frozen ranker searched 10,275 core declarations by the elaborated
statement alone. Reference proofs and identifiers were not ranking inputs.

| Condition | Original authored pilot | Confirmation cohort | Combined (descriptive) |
|---|---:|---:|---:|
| No hint | 12/24 | 16/24 | 28/48 |
| Ranks 1–3 | 15/24 | 19/24 | 34/48 |
| Ranks 1–6 | 17/24 | 20/24 | 37/48 |
| Ranks 7–12 | 13/24 | 18/24 | 31/48 |
| One designated reference | 20/24 | 22/24 | 42/48 |

On confirmation, ranks 1–6 added four proofs over no hint, lost none,
and added one beyond ranks 1–3. The two proofs unique to ranks 7–12
were not contained in the top-six wins: the top-six versus lower-six
comparison is four wins to two on discordant goals, not four to zero.
An isolated rerun reproduced all 48 width-arm outcomes. One ranks 7–12
trial (`option-bind-map-through-layer`) reached the 15-second wall cap in
both runs; no ranks 1–6 trial timed out. The top-ranked lemma alone matched
the no-hint score, so the result
does not justify using only the first result.

Top-six additions: `divisor-gcd-added-multiple`,
`mod-product-division-offset`, `option-bind-map-through-layer`,
and `reverse-selected-prefix`. Lower-six additions:
`quotient-remainder-offset` and `remainder-after-one-subtraction`.

## Decision

The retrieval benefit replicated. Six hints are a reasonable setting for
the next benchmark, but the marginal improvement over three is small and
uses more candidate branches. The original cohort chose the width, so the
combined numbers are descriptive, not 48 independent confirmatory cases.
Next, run an external textbook or Mathlib cohort with fixed candidates and
measure runtime/heartbeats as well as accepted proofs. Keep model weights
frozen until that test distinguishes retrieval from application failures.

All scores count complete Lean 4.36 proofs with the established axiom
allowlist. No model was loaded or trained.

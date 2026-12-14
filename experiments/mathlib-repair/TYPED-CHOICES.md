# Verified proof choices and residual search

All experiments use the previous repair pilot's Lean and Mathlib v4.36.0
pin. Probes are inserted before the original theorem. The reference proof
is replayed and axiom-audited to establish a positive control, but the
candidate generator and models never see it. Source-disjoint cohorts are
not guaranteed disjoint from the base model's pretraining.

## Exploratory results

| Cohort | Goals | Any verified one-step progress | Any one-step closure |
| --- | ---: | ---: | ---: |
| Repair pilot (four existing modules) | 24 | 23 | 0 |
| Transfer (List.TakeDrop, Finset.Card, Set intervals) | 21 | 19 | 0 |

A one-step shortlist contains at most three well-typed changing applications
or structural tactics plus a no-op control. It can include redundant actions
and regards any changed residual state as progress, not necessarily a
better state. Earlier local declarations are prioritized by name tokens;
this does not use the reference proof or retrieve over the whole library.
The transfer arm separately checks suggestions emitted by bounded
`exact?`; it added no closures.

On the 24-goal repair cohort, a bounded residual solver closed zero
proofs on 66 checked branches, including the direct solver. A control
exercised both successful and stuck residual proofs to check the harness.

On the 21-goal transfer cohort, a broader, 870-branch portfolio found an
axiom-audited proof on **11** goals, including the **2** that close with
the direct solver. The exhaustive portfolio is an oracle ceiling, not a
cost-matched ranking result. It solves 5/5 List, 6/8 interval, and 0/8 Finset
cardinality goals. Extensionality and reverse rewrites accounted for
most of the gain. The same residual solver is used with and without a
prefix under the same per-probe heartbeat bound; the portfolio tries more
probes, so total compute differs.

## Reproduction

Use the setup and pin in README.md, then obtain the caches for the modules
listed in the relevant coverage receipts. Run the following from this
directory. Set `MATHLIB` and `LEAN` to the pinned checkout and binary,
and `LEAN_PATH` from `lake env printenv LEAN_PATH` inside Mathlib.

```sh
python typed_choices.py --mathlib "$MATHLIB" --lean "$LEAN" --out /tmp/zr-pilot
python typed_choices.py --mathlib "$MATHLIB" --lean "$LEAN" --out /tmp/zr-transfer --cohort transfer --with-exact
python rollout_choices.py --mathlib "$MATHLIB" --lean "$LEAN" --out /tmp/zr-pilot --choices /tmp/zr-pilot/choices.json
python structural_choices.py --mathlib "$MATHLIB" --lean "$LEAN" --out /tmp/zr-transfer --choices /tmp/zr-transfer/choices.json
python -m unittest -v
```

Receipts are in `data/typed-choices`; larger JSON files use gzip.
These runs do not modify model weights.

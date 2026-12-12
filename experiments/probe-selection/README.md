# Choosing screening examples at a fixed budget

The previous [ranker pilot](../learned-conjecture-ranker) found that two
mixed-path probes brought the degree-rule baseline from eight to nine
Lean-certified identities, with three candidate queries per family.
This experiment asks whether we can get that result with two probes.

## Source-selected pair

Use the 17 labelled complement candidates to choose a single pair from
`D, R, DR, RD`. Maximize the number of source refutations detected; break
ties by total probe length, then lexicographically. Source fitting
evaluates 68 source candidate–word comparisons once. Target verdicts
are not read until after selection and ranking. On target families all
arms use the same rank rule: observed contradictions, then degree gap,
then expression size, then the statement hash.

The source chose `D, R`, already the original baseline, detecting 10 of
14 source refutations. Its budget-three score stayed at **8/9** across
the three archived families. None of the six fixed pairs matched the
four-probe **9/9**. This is evidence against one universal pair *within
this four-word pool*, not against every possible pair.

## Exploratory routing by expression type

After reviewing the fixed-pair result, we tested a simple rule: use
`DR, RD` when both sides are quadratic in the path statistics and
`D, R` otherwise. Degree here is a feature of the grammar, not an
inferred theorem. The same rule was applied across all families. This is
exploratory; it was not predeclared before seeing the fixed-pair run.

| Policy | Archived families | New woven family | Probe comparisons | Total input word steps |
|---|---:|---:|---:|---:|
| Source-selected `D, R` | 8/9 | 3/3 | 122 | 122 |
| Routed two-probe rule | 9/9 | 3/3 | 122 | 146 |
| All four words | 9/9 | 3/3 | 244 | 366 |

The routed rule matched the four-probe yield on this suite at half the
candidate–word comparisons, but its input words were longer than those in
the fixed two-probe arm. Comparisons and word lengths are proxy costs,
not measured runtime. These counts are true statements retrieved within
three candidate queries per family using independent Lean labels, not
live proof-search performance.

## Fresh control: weaving paths

Woven paths replace down with `DR` and right with `RD`. Lean accepted
three identities and fifteen concrete refutations. A false variant
adds `max(0, length − 2)` to the correct area formula. It matches the
correct law on all four probe words but fails at `DDD`. That control
makes explicit why reaching the ranking ceiling is not equivalent to
proving the claims or eliminating every false alternative.

The routed policy is a candidate baseline, not a promotion. Next,
freeze it and compare it with the same controls on independently
chosen families and longer adversarial probes.

```sh
python -m discovery.select_probes --lean lean --out probe-selection-run
lean probe-selection-run/WeaveCertificates.lean
```

Requires Lean 4.36.0. See the [all-pairs results](run.json) and the
[Lean-checked woven statements](WeaveCertificates.lean). No language-model
weights were used or updated.

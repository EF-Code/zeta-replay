# Statement-only transport replication

Freeze up to 30 named instances across the same six Mathlib families, excluding
previous target modules and explicitly excluded topics. The pinned source tree,
rather than a previously compiled subset, supplies the module inventory. The
selection reads declaration headers, never ranks by proof body or tactic success.
Stop selection before compiling any new goals. Do not replace an unelaborated
target. Report intended, elaborated, accepted, paired gains/losses, and wall
time separately; the two reused controls are not in the scored cohort.

Run the original 4/10 versus 1/10 benchmark runner unchanged: native tactics
including bounded Aesop versus the same tactics plus automatic class transport.
Both get 250,000 heartbeats and 50 seconds per goal and use independent Lean
replay plus axiom audit. Keep the solver default unchanged.

## Result

| Frozen targets | Elaborated | Native accepted | Transport accepted | Paired wins / losses |
| ---: | ---: | ---: | ---: | ---: |
| 16 | 15 | 1 | 2 | 1 / 0 |

Unscored: `interPairsFilter_neBot` did not resolve under its extracted name;
the frozen target was not replaced. On the full frozen denominator the counts
are 1/16 and 2/16. Thirteen elaborated targets were solved by neither arm.
Both arms proved the finite Dirac measure instance. Only transport proved
`SimpleGraph.componentComplFunctor_finite`. The false guard failed both
arms and the ordinary true guard passed both arms.

Summed proof-attempt wall time across scored targets was 26.694 s for native
and 51.862 s for transport, excluding elaboration and replay. This is one
aggregate observation, not a latency benchmark. One discordant pair is not
evidence for a broad improvement. Keep transport opt-in and leave the default
unchanged. The next useful experiment is a prespecified eligibility gate
that can skip unproductive transport attempts, evaluated on new goals rather
than fitted to this result.

Pinned environment: Lean 4.34.0, Mathlib
`5ed2965256430c3649e86755f9576b54eca72435`. With those modules cached and
`LEAN_PATH` from Mathlib's `lake env`, run from the repository root:

```sh
python -m discovery.textbook_statement_replication run --lean "$LEAN" \
  --mathlib "$MATHLIB" --out /tmp/receipt.json
```

A supplementary Lean audit replayed all three successful arms and traversed
their declaration dependencies. None relied on its own masked instance. A
direct dependency canary was rejected and an independent proof canary passed.
The raw timing receipt and dependency audit are separate files.

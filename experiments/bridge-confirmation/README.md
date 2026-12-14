# Independent confirmation of width-six Lean retrieval

The primary outcome is the difference in kernel-accepted proofs between
ranks 1–6 and ranks 7–12, with the same maximum number of applications
and checker budgets. The no-hint fixed symbolic closer gives a second
baseline. Ranks 1–3 measure the cost/benefit of widening. Reference-one is
an additional diagnostic, not an upper bound on provability.

This is a second cohort of 24 newly authored cases across lists, natural
numbers, options and arrays. It includes a family absent from the first
live-retrieval benchmark. References are checked before ranking; a proof
outcome cannot affect inclusion. No candidate identities, weights, closer
or heartbeat cap were changed from the first benchmark. The runner was
parameterized only to load another cohort and put results beside it.
The 24 original live-retrieval cases and the published adapter training
corpus are not used as a source of new goals. Both cohorts are reserved for
evaluation. No model weights are loaded or changed.

```sh
r=experiments/live-lemma-bridge/run.py
c=experiments/bridge-confirmation/cohort.py
python "$r" --lean /path/to/lean --cohort "$c" freeze
python "$r" --lean /path/to/lean --cohort "$c" --wider freeze
python "$r" --lean /path/to/lean --cohort "$c" evaluate
python "$r" --lean /path/to/lean --cohort "$c" --wider evaluate
```

A pass requires a complete proof checked by Lean 4.36 with the established
axiom allowlist. On this small authored benchmark, avoid generalizing to
textbook or open research problems.

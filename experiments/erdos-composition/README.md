# Composing finite checks into all-depth digit-set proofs

The [warm-up](../erdos-proof-warmup) established by finite computation that
62 is missing at four digits in bases 3 and 4. Its unassisted prover did
not show that 62 remains missing at every depth. This experiment uses a
checked reduction to connect those two statements.

For a sum equal to a natural number `z`, each summand is at most `z`.
If `b^k > z`, a base-`b` word with digits in `{0,1}` representing a
summand cannot have any nonzero digits at position `k` or above.
`zrPairTruncate` proves that membership at arbitrary depths therefore
implies membership at the computed cutoffs. Lean then checks the
finite non-membership and composes it with the rule.

| Lean check | Unassisted tactic slate | Reduction without library | Reduction with library |
|---|---:|---:|---:|
| Known warm-up absence (62) | 0/1 | 0/1 | 1/1 |
| Other targets in bases 3 and 4 | 0/1 | 0/1 | 1/1 |
| Absence with changed bases | 0/3 | 0/3 | 3/3 |
| False absence claims accepted | 0/3 | 0/3 | 0/3 |

The controls are independently certified by giving finite depths at
which each number is present. One control is 27, exactly a power of
three: a non-strict cutoff would omit a legal representation. The
production cutoff uses strict inequality, also checked by Lean.

The original tactic slate has up to eight checks per target, while the
two reduction arms each have one, with the same heartbeat and timeout
limits. The library-removal arm leaves the same explicit lemma call in
the tactic; its comparison checks dependence on the rule, not whether a
general-purpose planner could infer it. The suite was selected for this
authored rule, including its known development failure. There is no
held-out evidence for model transfer, automated lemma invention, or
progress on the original Erdős density statement.

Next, compare a frozen premise-selection policy and simple baselines
with the same candidate library and fixed search budget, on families
for which digit truncation does not apply. Preserve failures and keep
the existing development cases out of the blind score.

```sh
python -m discovery.erdos_compose --lean lean --out /tmp/erdos-composition
lean /tmp/erdos-composition/Certificates.lean
```

[Per-attempt results](run.json) · [Lean certificates](Certificates.lean)

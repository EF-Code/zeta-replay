# Counterexample-triggered grammar switching

This experiment starts with a single quadratic in the input. If a
Lean-checked counterexample rules it out, the adaptive policy tries
two separate degree-at-most-two formulas in the quotient `n / 2`,
one for each parity. The comparator starts immediately with the
parity grammar. Each policy gets up to eight distinct observations
and two Lean adjudications per task. The proposer uses the previous
finite-difference routine and numerical observations, not known
formulas.

| Task | Switch after refutation | Start with parity |
|---|---|---|
| Count odd indices below n | Parity law proved | Parity law proved |
| Sum odd indices below n | Parity law proved | Parity law proved |
| Sum even indices below n | Parity law proved | Parity law proved |
| Plain increasing charge | Plain law proved; no switch | Parity law proved |
| Charge with a period-three component | Both proposals refuted | Parity proposal refuted |
| **Total** | **4 proofs / 37 observations / 9 Lean checks** | **4 proofs / 39 observations / 5 Lean checks** |

For the odd-count case, the plain fit predicts three odd entries
below 3. Lean checks that the actual count is one. Interpolating
even and odd inputs separately then gives the same quotient
formula in both branches: `n / 2` with natural-number division.
The generated Lean proof covers all natural numbers. The odd-sum
and even-sum examples also use the same paired induction template.

The period-three control is `n*n + n/3`. The parity proposal still
fails at input 6: it predicts 39 instead of 38, and Lean checks
that counterexample. Neither policy claims a theorem for this
case. This run tests a switch to a predefined parity grammar; it
does not infer the correct period or learn a new grammar.

The switch saves two observations by preserving the simpler
representation on the plain charge, but it spends four more Lean
checks overall. It is not a speed win on these five tasks.
Observation counts are distinct values consumed by each policy;
a shared Lean evaluator materializes the finite bank, and the
recorded values are independently checked in the final certificate.
Final rechecks are not charged as hypothesis attempts. This is a
small diagnostic suite of known identities, not evidence of
theorem discovery in arbitrary domains. No weights changed.

```sh
python -m discovery.parity_switch --lean lean --out parity-run
lean parity-run/Certificates.lean
```

Use Lean 4.36.0. See the [run log](run.json) for observation and
adjudication traces and the [Lean certificate](Certificates.lean)
for accepted laws and refutations.

# Selecting a residue period

The [parity experiment](../parity-grammar-switch) switched to period
two after a counterexample. Here the proposer selects among periods
one through four. It fits degree-at-most-two Newton polynomials
on residue classes from numerical values only; it does not use an
answer formula. The [protocol](../../docs/residue-period-protocol.md)
specifies the fixture set and matched budgets.

| Fixture | Selected period | Incremental observations | Universal Lean result |
|---|---:|---:|---|
| Plain charge | 1 | 7 | Proved |
| Count odd indices | 2 | 11 | Proved |
| Third-step fee | 3 | 14 | Proved |
| Increasing third-step scan | 3 | 14 | Proved |
| Fourth-step fee | 4 | 18 | Proved |
| Seventh-step fee | None supported | 13 | Abstained; all four fits refuted |

Both the incremental selector and the full-window comparator
proved **5 of 6** and stopped on the seventh-step negative control.
The incremental policy consumed **77 target observations**, versus
**108** for the comparator, a **28.7% reduction**. Both made 16
Lean adjudications. The observation counts track distinct values
read by the two policies; the implementation materializes the
available numerical window in a shared Lean process. This is a
query-count comparison, not a runtime claim.

The proof generator uses an induction over the quotient, keeping
one assertion for each residue and then lifting the result to all
natural inputs. The same generated template handles periods three
and four. A checked counterexample rules out each proposed formula
for the negative control. The code does **not** infer period seven;
that case is beyond its declared search.

This pilot tests choosing among available representations, not
learning arbitrary mathematical languages. It includes known cases
from the parity experiment and three additional fixtures. Lean
checks the observations, universal claims, and concrete
counterexamples. No model weights changed.

```sh
python -m discovery.residue_period --lean lean --out residue-run
lean residue-run/Certificates.lean
```

Use Lean 4.36.0. See the [run log](run.json) for per-period decisions
and costs and the [Lean proofs and refutations](Certificates.lean)
for the audited evidence.

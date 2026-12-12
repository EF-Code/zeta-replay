# Escalating beyond the original period limit

The [previous selector](../residue-period-selection) stopped at
period four. Here extension to periods five through eight is
conditional on evidence rejecting **each** original period.
For a fixed residue, four consecutive quotient values of any
quadratic satisfy `y3 + 3*y1 = 3*y2 + y0`. Lean proves this
identity and checks the unequal values that refute proposals.
An additional observation at input 31 challenges surviving fits.

| Case | Chosen period | Result |
|---|---:|---|
| Plain charge | 1 | Universal Lean proof |
| Third-step fee | 3 | Universal Lean proof |
| Fifth-step meter | 5 | Universal Lean proof |
| Combined two- and three-step fees | 6 | Universal Lean proof |
| Previously unsupported seventh-step fee | 7 | Universal Lean proof |
| Eighth-step meter | 8 | Universal Lean proof |
| Cubic meter | None | All eight periods excluded |
| Late surcharge | 1 candidate | No universal proof; reserved input refutes it |

Both arms proved **6 of 8** and performed **39 Lean
adjudications**. Checking one residue at a time used **148**
distinct target observations, versus **155** when prefetching
the first three values for every residue. All seven saved
observations came from rejecting the cubic control sooner.
There was no observation gain on the successful cases.

The late surcharge agrees with the quadratic throughout the
screening window. The prover did not certify it, so the
selector abstained without trying larger periods. The reserved
check at input 40 returned 1601 rather than the candidate's
1600, and Lean independently checked the inequality. A proof
failure is not an explanation of the right representation.

The generic Lean proof generator uses residue induction,
normalizes division by divisors of the selected period, and
keeps those arithmetic checks out of unrelated tactic
contexts. This is what lets one proof template handle the
mixed period-six fee and higher periods. The synthesizer sees
numeric observations, not the answer formula or proof.

The period and degree ranges are still finite. These are
known mathematical identities in a designed grammar. The
logical observation comparison is not a wall-clock speed
claim. No model weights changed.

```sh
python -m discovery.period_escalation --lean lean --out escalation-run
lean escalation-run/Certificates.lean
```

Use Lean 4.36.0. See the [protocol](../../docs/period-escalation-protocol.md),
[run log](run.json), and [Lean certificates](Certificates.lean).

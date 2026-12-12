# Transfer from grid paths to program cost

The [grid-path revision experiment](../counterexample-revision)
synthesized and proved a law for all repeat counts. This pilot keeps
the finite-difference proposer pinned and moves to scalar operation
counts: fixed charges, growing charges, and simple list work. The
programs share a small arithmetic language but do not use grid paths.

The proposer reads Lean-evaluated numerical inputs at 0 and 1,
challenges the linear prediction at 2 and 3, and may add a single
quadratic term after a checked refutation. A uniform induction
template has at most two adjudications per task, including any
refutations. The candidate statuses are frozen before the reserved
observations at 4, 7, 8, and 13 are loaded.

| Program | Frozen pipeline | Independent diagnosis |
|---|---|---|
| Fixed charge per step | Proved | Linear law |
| Sum of odd charges | Proved after revision | Quadratic law |
| Growing list allocation | Proved after revision | Quadratic law |
| Rectangular list sum | Candidate not proved by the template | Correct; adding the list replicate-sum lemma gives a Lean proof |
| Sum of square charges | Revised prediction refuted at input 3 | The degree-two grammar cannot fit the recorded sequence |
| Delayed extra charge | Candidate not proved by the template | False; the claim fails at input 8, beyond the synthesis window |

The frozen pipeline certified **three of six** universal laws. It
also synthesized a fourth correct law but lacked a proof step; that
separate diagnostic proof is not counted as automatic success.
The two false laws received concrete Lean-checked refutations.
No finite observations were counted as universal proofs.

This is a transfer result in a small, deliberately low-degree
setting with a uniform domain adapter. It is not a result about
unrestricted theorem discovery. The missing lemma and the missing
expression are different failure classes: add lemma retrieval for
the former, and broaden the candidate language or find more
informative probes for the latter. No neural weights were used or
updated.

```sh
python -m discovery.program_cost --lean lean --out cost-transfer-run
lean cost-transfer-run/Certificates.lean
```

Use Lean 4.36.0. The [run log](run.json) pins the prior reviser digest
and gives each candidate, observation, and adjudication. The
[Lean certificates](Certificates.lean) include reserved-value
checks, audited proofs, refutations, and the separate reference proof.

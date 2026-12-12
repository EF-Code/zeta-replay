# Recursive weight training: two-cycle CPU pilot

ZetaReplay's small conjecture ranker now updates from its own
Lean-adjudicated outcomes. This experiment runs the complete loop:
rank a typed conjecture slate, check selected claims, update weights
on discovery outcomes, and compare the challenger with its parent.

| Cycle | Cumulative replay (proved / refuted) | Parent on reserved families | Challenger | Decision |
|---|---:|---:|---:|---|
| 1 | 5 / 7 | 4/6 | 5/6 | Promote candidate 1 |
| 2 | 9 / 15 | 4/6 | 4/6 | Keep candidate 1 |

Candidate 2 starts from the promoted candidate 1, not the initial
weights. Its weights changed, but the update did not improve the
confirmation score, so it was not promoted. The confirmation families
differ between rounds; do not read the table as a score trajectory on
the same benchmark.

## Evidence and controls

- The [manifest](manifest.json) fixes whole path transformations for
  discovery and confirmation. All eight are different. These are
  transfer checks within one simple mathematical domain.
- Shortlisted discovery claims go through Lean. A universal theorem
  gives a positive example, while a kernel-checked concrete refutation
  gives a negative example. A failed proof without a checked
  counterexample is unknown and never enters replay. Confirmation
  queries do not enter training.
- Parent and challenger use the same two probes per candidate, the same
  prover, and one selected candidate per property per confirmation
  family. The gate requires a strict total gain with no family
  regression. Equal scores never promote.
- Checkpoints bind their parent and input data by SHA-256. The run log
  records every selected claim, verdict, query and gate decision. The
  training payload is archived separately for each round, and the
  complete certificate was rechecked by Lean with an axiom allowlist.
- The small candidate language and deterministic proof strategy are
  deliberately constrained. Neither the training nor the evaluation
  used the released Qwen adapter. None of the identities is a claim of
  mathematical novelty.

## Reproduce

```sh
python -m discovery.recursive --lean lean --out recursive-run
lean recursive-run/Certificates.lean
LEAN_BIN=lean python -m unittest discover -s tests -p test_discovery_recursive.py -v
```

Use Lean 4.36.0. See the [run log and artifact digests](run.json),
[initial weights](checkpoints/initial.json),
[promoted weights](checkpoints/candidate-1.json),
[rejected weights](checkpoints/candidate-2.json),
[round-one training rows](training/round-1.json),
[round-two training rows](training/round-2.json), and
[proofs and refutations](Certificates.lean).

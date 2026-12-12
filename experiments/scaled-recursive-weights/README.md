# Scaling the recursive conjecture ranker

The [previous training pilot](../recursive-weights) generated 128
conjectures per path transformation and checked 12 discovery selections
per cycle. This run widened the grammar to 349 per transformation,
shortlisted 72 claims over six training transformations, and admitted all
72 after checking their proofs or refutations in Lean (16 proved and
56 refuted).

| Model | Trainable weights | Weights changed | Lean-proved on held-out transformations |
|---|---:|---:|---:|
| Promoted incumbent | 11 | 0 | 13/18 |
| New matched small update | 11 | 11 | 13/18 |
| New wide update | 171 | 163 | 13/18 |

Both challengers were trained on the same evidence, with the same
optimizer schedule and the same prior scores at initialization. The
wide challenger adds interaction features, with zeros for its new
weights at initialization. Each arm had 18 confirmation queries: one
candidate each for the right count, down count, and area on six unseen
transformations. Whole transformations were disjoint from training and
the previous recursive pilot. Counts of changed weights use absolute
deltas greater than `1e-10`.

Both challengers chose the same new claims. They replaced five
incumbent queries but did not improve any family score. Neither cleared
the strict-gain gate, so the earlier incumbent remains active. This
compares ranker capacity **at the same training data and query budget**;
it does not separately estimate the effect of expanding data versus
the previous experiment, whose confirmation set was different.

## What failed

Every miss was an area claim. The routed area probes `DR` and `RD`
have the same counts: one right and one down. The candidates share
the same coefficient on the original area, so both probes only
constrain the sum of the two count coefficients and the constant.
The verifier found that the empty path already refuted nine of the ten
failed arm-specific choices when counting the incumbent and one of the
identical challenger arms. A useful next test is whether probes with
different count vectors separate those terms before ranking, and
whether the gain survives at the same cost.

## Reproduce

```sh
python -m discovery.scale --lean lean --out scaled-run
lean scaled-run/Certificates.lean
LEAN_BIN=lean python -m unittest discover -s tests -p test_discovery_scale.py -v
```

Use Lean 4.36.0. The [manifest](manifest.json) and [run log](run.json)
record fixed splits, all selected conjectures, verdicts, hashes, and
promotion decisions. The [training data](training.json),
[all three checkpoints](checkpoints), and
[Lean certificates](Certificates.lean) are archived. The released
Qwen adapter was not modified.

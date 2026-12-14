# Lean-verified repair pairs

This pilot prepares verifier-anchored training data for ZetaReplay without
updating any model weights. Each matched example has the same Lean goal and
local context, one complete proof, and two independently checked near-misses.
One negative application has a type mismatch; the other executes but leaves
open goals. An incomplete tactic may still be useful as a search action. It
is rejected here only because the task is to return a **complete** proof.

| Split | Tactic families | Distinct states | Preference pairs |
| --- | ---: | ---: | ---: |
| Training | 10 | 60 | 120 |
| Validation | 3 | 18 | 36 |
| Public controls | 3 | 18 | 36 |
| Total | 16 | 96 | 192 |

All 96 proofs elaborated and passed the kernel with an axiom audit. All 192
rejected arms failed in the assigned category at the matching state. There are
288 theorem checks, not 288 independent problem instances. Examples are
authored Core Lean templates with six variants per family; none came from
ZetaReplay's earlier benchmark targets. Family-group splits catch exact
template leakage only. Some underlying techniques, such as congruence,
are shared across groups, and the public control solutions are visible in
this repository. **Neither split is evidence of broad mathematical transfer.**

A fixed `assumption / rfl / solve_by_elim` baseline closed 48/96. These data
are sufficient to exercise the pipeline, not sufficient on their own to
justify Colab training or a checkpoint promotion. Older ProofNet-Verified
goals remain diagnostic only and were not reused as training inputs.

## Reproduce

From this directory with Lean 4.36.0:

    python build.py --lean /path/to/lean --out data
    python baseline.py --lean /path/to/lean --out data/baseline.json
    python -m unittest -v
    python export_train.py --out /tmp/zr-training

The exported training views separate the 60 unique successful completions
from the 120 matched preference examples. Checker diagnostics are retained in
the audit data but are not visible to either model arm. The exporter refuses
a mismatched input digest or any non-training family. Explicit Lean messages
must support each label; malformed fixtures or unexpected errors abort.

## Before training or promoting

Collect verified pairs from more diverse, short Mathlib proofs and from
real rejected generations, without mining future evaluation families.
Then freeze an independent, source-disjoint evaluation and compare the
original base, the existing frozen adapter, SFT-only, and SFT followed by
preference training. Use the same prompt envelope, search procedure,
attempt budget, token budget, and Lean heartbeat limit in every arm.
Score complete proofs accepted by Lean; report pass-at-k by theorem family
and show losses as well as wins relative to the frozen checkpoint. Do not
promote on aggregate gain alone if a previously working family regresses.

Method inspiration: [SelfForge's execution-verified preference recipe](https://joshuawarren.com/blog/selfforge-35b-the-deep-engineering-recipe/).

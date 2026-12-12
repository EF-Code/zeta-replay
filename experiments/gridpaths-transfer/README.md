# Grid-path transfer pilot · 12 December 2026

The published adapter solved two near variants the frozen base did not.
Neither checkpoint solved a transfer goal. This run does not establish
transfer to proofs that require different reasoning.

| Lean-accepted goals, up to 3 attempts | Qwen base | ZetaReplay adapter |
|---|---:|---:|
| Near grid-path variants | 0/6 | 2/6 |
| Different proof structure | 0/6 | 0/6 |
| Total | 0/12 | 2/12 |

The adapter passed three of 36 attempts, on two distinct goals: the area
equation for an added right step and strict area growth for an adjacent
corner turn. The base passed none. The frozen proof-text filter rejected
33 of 36 base completions and two of 36 adapter completions; the remainder
were checked by Lean. The base often repeated the goal or prompt header.
The adapter more often produced tactic-like text. The result is evidence
about this particular completion setup, not a separation of proof reasoning
from learned answer format.

## Protocol

- [Frozen inputs and checker](https://github.com/EF-Code/zeta-replay/tree/de7008a033e86fbcab7889c9475c77ab32ca822c/eval).
  All 12 reference proofs passed Lean 4.36.0. None of the normalized
  goal states exactly matched one of the 41 training states.
- Free Colab Tesla T4, one pinned Qwen checkout, NF4 weights and FP16
  compute, adapter disabled for the base arm. Identical contexts, greedy
  generation plus two seeded samples, 96 new tokens per attempt.
- No proof feedback or retrieval. Malformed candidates consumed an attempt.
  The checker elaborated each admissible body in isolation and rejected
  unapproved axioms. References were not passed to the generator.
- [Exact generations](generations.json), [run provenance](run.json), and
  [per-attempt Lean verdicts](scores.json). The 12 related goals form a
  small diagnostic, not a representative sample of Lean proofs.
  Zero solves on the harder tier leave a floor effect.

## Training decision

Keep the 41-example release unchanged. Before another fine-tune, diversify
the proof traces across upstream modules rather than adding more adjacent
corner variants. Keep the current probes out of training. Predeclare a
second, instruction-explicit prompt for both arms to check how much of the
near-tier gap follows from formatting; keep its score separate. Use a larger
suite with independent lemma families as the next transfer gate.

The [next extraction shortlist](../../eval/expansion-sources.json) pins three
source files and their hashes, covering interlacing inequalities, finite sums
over block matrices, and differentiability. The files were inspected but no
new traces were released or used for training.

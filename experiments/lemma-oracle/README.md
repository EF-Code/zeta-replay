# Frozen lemma-hint diagnostic

This pilot asks whether supplying one reference-useful declaration helps the
published ZetaReplay adapter close a previously unseen goal. The same
comparison runs with the LoRA disabled, on the same base model. No training.

## Protocol

- Sixteen authored Lean 4.36 goals: four apiece in list properties, natural
  arithmetic, option reasoning and finite indices. These are not grid-path
  variants. Generic library results can have appeared during base pretraining;
  this is not a demonstration of theorem novelty or a textbook benchmark.
- For each goal, the checker first verifies a proof that actually uses the
  named reference lemma. It renders both hints with Lean's `#check`. The
  reference script is never part of a model prompt.
- The three arms show no declaration, one real but not directly
  goal-closing related declaration, or the reference-useful declaration.
  All declarations are available in the same Lean environment in every
  arm. The related controls match topical relevance, not token length or
  application difficulty. The oracle may still require other lemmas.
- Primary endpoint: paired warning-free kernel acceptance at one greedy
  attempt and at most 64 generated tokens, same prompt template and runtime.
  Count rejected format, incomplete proof, and checker errors as failures.
  Report scores by model/arm and list per-goal changes. A missing row is a
  failed run, not a failed proof. No repair loop, Lean feedback, or search.
- Reference-lemma assistance measures potential upside from giving better
  retrieval, not live retrieval quality. Failures with a useful hint measure
  what this generator and budget leave unresolved after the hint. They can
  include formatting losses as well as inability to apply a lemma.
- An advantage on this cohort informs the next experiment, not a checkpoint
  promotion. Do not train on these 16 goals if reusing them for comparison.

## Reproduction

```sh
d=experiments/lemma-oracle
python "$d/check.py" --lean /path/to/lean freeze
python "$d/infer.py" "$d/generations.json"
python "$d/check.py" --lean /path/to/lean score "$d/generations.json" "$d/scores.json"
```

CPU uses BF16, unlike the previous Colab NF4 pilot. The comparison is
internal to this run; do not compare absolute scores across the two pilots
as if precision, goal set, and decoding were identical.

## Source-completion follow-up

The inspected initial completions exposed a prompt-format confound: the
non-instruction-tuned base sometimes continued the prompt or emitted a
declaration type instead of writing a tactic. Retest all the same cases with
a native Lean theorem header ending in `:= by` and hints as comments. This
is a follow-up on the same cohort, not a new generalization result. Greedy
decoding still allows at most 64 tokens; it stops at the first blank line
(one predetermined completion boundary), and the continuation is dedented
before it goes to the same checker. The alternate protocol changes framing
and completion boundary together, so we do not attribute differences to one
of those changes in isolation.

```sh
python "$d/check.py" --lean /path/to/lean freeze --source-style
python "$d/infer.py" "$d/source-generations.json" --prompts "$d/source-prompts.json" --stop-at-blank-line
python "$d/check.py" --lean /path/to/lean score "$d/source-generations.json" "$d/source-scores.json"
```

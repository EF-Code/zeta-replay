# ZetaReplay: frozen lemma-hint pilot

16 fresh Lean goals across four domains. One greedy, 64-token attempt per goal, condition and model. No feedback or proof repair. All reference scripts passed Lean.

| Frozen model | No hint | Related lemma | Reference-useful lemma |
|---|---:|---:|---:|
| Base | 0/16 | 0/16 | 0/16 |
| Adapter | 0/16 | 0/16 | 0/16 |

## Paired outcomes

The comparison uses the same goals, not independent samples. A useful hint can also distract a model that finds a different proof unaided.

| Model | Comparison | Hint-only wins | Control-only wins | Exact paired p (descriptive) |
|---|---|---:|---:|---:|
| Base | Useful vs. none | 0 | 0 | 1.000 |
| Base | Useful vs. related | 0 | 0 | 1.000 |
| Adapter | Useful vs. none | 0 | 0 | 1.000 |
| Adapter | Useful vs. related | 0 | 0 | 1.000 |

## Per-goal outcomes

✓ = accepted by Lean. Cells use no hint / related lemma / useful lemma.

| Domain | Goal | Base | Adapter |
|---|---|---|---|
| list | `list-image-filter` | – / – / – | – / – / – |
| list | `list-filter-union` | – / – / – | – / – / – |
| list | `list-shifted-index` | – / – / – | – / – / – |
| list | `list-mapped-tail` | – / – / – | – / – / – |
| nat | `nat-gcd-projection` | – / – / – | – / – / – |
| nat | `nat-gcd-converse` | – / – / – | – / – / – |
| nat | `nat-shifted-power` | – / – / – | – / – / – |
| nat | `nat-small-mod-sum` | – / – / – | – / – / – |
| option | `option-map-witness` | – / – / – | – / – / – |
| option | `option-bind-total` | – / – / – | – / – / – |
| option | `option-bind-missing` | – / – / – | – / – / – |
| option | `option-default` | – / – / – | – / – / – |
| fin | `fin-reversed-injective` | – / – / – | – / – / – |
| fin | `fin-unequal-projections` | – / – / – | – / – / – |
| fin | `fin-bounded-add` | – / – / – | – / – / – |
| fin | `fin-reflection-sum` | – / – / – | – / – / – |

## Useful-hint output audit

| Model | Accepted | Accepted and explicitly named the supplied lemma | Format rejected | Other non-accepted |
|---|---:|---:|---:|---:|
| Base | 0 | 0 | 13 | 3 |
| Adapter | 0 | 0 | 0 | 16 |

Name use is lexical evidence in an accepted proof, not an extracted kernel dependency.

## Reproducibility

- Prompt SHA-256: `dd5860e256c753ee8915657ffb8bc893c3b8f28e0573dc611400457c7364a716`.
- Qwen2.5-Coder-1.5B revision: `df3ce67c0e24480f20468b6ef2894622d69eb73b`.
- Published ZetaReplay adapter revision: `48679d2f79cead6bb205d1ad1353060295865d38`.
- Runtime: CPU, BF16 base, PyTorch 2.15.0+cpu, Transformers 4.57.6, PEFT 0.18.1, Lean 4.36.0.
- No exact target string overlapped the 41 published fine-tuning rows after whitespace normalization. Pretraining overlap is unknown.
- The related declaration is a topical control, not a token-length-matched placebo. This pilot estimates the benefit of showing one known useful declaration, not the accuracy of the live retriever.
- The scored unit is the whole model completion, optionally unwrapped from one Lean code fence, verified without placeholder axioms. No prefixes or partial proofs are credited.
- All 16 goals are reserved for evaluation. Do not train on them for future comparisons.

- Base safetensors SHA-256: `535485b26038ac24f4e8a86e1a73ed417d8992e3192f6305b7fcc4fb92efa210`.
- Adapter safetensors SHA-256: `4135a5176bd02e75d1e20167113bc25962bdfee5a44aa3fc270af6c905b1d441`.

## What failed in the goal-state prompt

The adapter produced tactic-shaped text for all 16 useful-hint attempts.
None elaborated into a proof. Eleven attempts logged an unknown identifier,
and only four explicitly named the supplied declaration. The base lost 13
of its 16 useful-hint attempts to the format gate, so its zero is not a
clean measure of proof skill.

A post hoc namespace repair was eligible for five outputs: the checker
reported the exact unqualified basename of the useful lemma as unresolved.
Replacing that name with its supplied qualified spelling rescued **0/5**.
For example, repairing `bind_eq_some_iff` to `Option.bind_eq_some_iff` does
not by itself construct the witness and use the premise relating its value
to the output. The bottleneck is not merely finding or spelling a lemma.
A useful follow-up should distinguish **applying** the lemma from
**closing the residual goals** it leaves.

## Native Lean source-completion follow-up

Both models again solved **0/16** in each of the no-hint, related-hint,
and useful-hint conditions. This was a second probe on the same goals,
not 16 additional goals. The source framing did not fix the base-model
format confound: 15/16 useful-hint completions were format-rejected.
The adapter was format-accepted in all 16 useful-hint attempts but never
named the supplied declaration exactly in this framing, and 13/16 logged
an unknown identifier.

The practical conclusion is narrower than “retrieval doesn't matter.”
Presenting a verified useful lemma as text did not rescue this frozen
generator under either tested prompt and a one-attempt budget. For the
adapter, the next controlled comparison should start from the same goals
but use Lean to execute a verified lemma application, then give the model
only the remaining goal state. Include a test of whether the model can
emit the application itself. This separates copying/using a retrieved
lemma from finishing the proof. Keep the weights frozen for that comparison.

- Source prompt SHA-256: `678fe19299c833d22390f1e3f202b5a9b113f580085f055d6fbc80811efed83b`.
- Full corpus for this round: 16 goals, 192 generated attempts across two
  models, three hint conditions and two prompt framings.
- Verification: all 16 authored reference proofs passed Lean 4.36.0.
  The repository Python suite ran 85 tests: 66 passed, 19 skipped.

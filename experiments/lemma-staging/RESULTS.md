# ZetaReplay: applying a lemma versus closing the residual

All 16 authored starts and suffixes were verified together by Lean 4.36.0. Each verified start changed the local context or target and left exactly one open goal. These are the same 16 held-out goals as the lemma-hint pilot, not a fresh cohort.

## Frozen models

| Model | Application: compatible named prefixes | Application: direct proofs | Application: named changed states | Residual proofs |
|---|---:|---:|---:|---:|
| Base | 0/16 | 0/16 | 0/16 | 0/16 |
| Adapter | 1/16 | 0/16 | 2/16 | 3/16 |

The named changed-state endpoint is weaker than proof acceptance. Reference-suffix compatibility can miss a valid alternative prefix using different hypothesis names.

| Model | Application format rejected | Residual format rejected | Residual proofs |
|---|---:|---:|---|
| Base | 13/16 | 14/16 | None |
| Adapter | 0/16 | 0/16 | `option-bind-total`, `option-bind-missing`, `fin-reversed-injective` |

## Symbolic controls

| Method | No hint / original state | Related hint | Useful hint / staged state |
|---|---:|---:|---:|
| Fixed Lean closer | 8/16 | not tested | 12/16 |
| Bounded action bridge followed by fixed closer | 8/16 | 8/16 | 12/16 |

The four bridge wins not obtained by the no-hint control were: `nat-shifted-power`, `option-map-witness`, `option-bind-total`, `option-default`. No previously solved case was lost. These are also the four wins from the hand-verified staged control.

The bridge uses the declaration name plus goal-local names. It does not read the reference starter or suffix. The useful declaration is still supplied by the benchmark, not discovered by retrieval. The bridge also spends more search than the no-hint closer, but the related-hint arm spends the same allowed branches as the useful arm. Neither symbolic comparison is compute-matched to raw model generation.

All three adapter residual wins were already solved by the bridge. Conversely,
its one suffix-compatible application, `simp [h, Fin.val_add]`, was on
`fin-bounded-add`, which the generic bridge did not close. This is evidence
that the adapter can propose an occasional useful move, not yet evidence
that it adds a fully verified proof to the hybrid. A retrieval test should
measure incremental accepted proofs over the symbolic baseline, as well as
application progress.

## Next experimental decision

Keep the weights frozen. Evaluate this bridge with real retrieval on an unseen cohort; compare against the same no-hint closer and preserve equal candidate and heartbeat caps. Do not train on these 16 examples if retaining them for comparisons.

## Reproduction

- Model prompts SHA-256: `fa6f30619352dbf4dbbe1ce06fc29e8bfa1128ce1b330e227ed26373b6c4a44f`.
- Base revision: `df3ce67c0e24480f20468b6ef2894622d69eb73b`; adapter revision: `48679d2f79cead6bb205d1ad1353060295865d38`.
- 64 total model attempts, CPU BF16, single greedy attempt capped at 64 tokens. PyTorch 2.15.0+cpu, Transformers 4.57.6, PEFT 0.18.1.
- No weights changed. Python suite: 86 tests, 67 passed and 19 skipped.

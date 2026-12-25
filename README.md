# ZetaReplay

Can tuning on one large formal proof help a model prove new lemmas that use the same techniques?

ZetaReplay extracts Lean goal transitions from a pinned edition of the formalization of Alpöge's Riemann Hypothesis proof. It is a standalone experiment in Applied Machine Hermeneutics: change one training input, then test whether a specific capability transfers.

## Repository-derived Lean reinforcement environment

A [Lean-native Repo2RLEnv extension](experiments/repo2rl-lean) verifies five authentic GridPaths proof reconstruction episodes, separates private theorem contracts from learner-visible state, and exports local-only Harbor bundles. Oracle/no-op controls pass in the trusted local verifier; container rollouts and model training remain future gates.

The [expanded multi-step collection](experiments/repo2rl-lean-multistep) verifies 20 pinned declarations, including eight multi-action episodes. The [Harbor isolation work](experiments/harbor-isolation) stages a minimal no-source runtime and specifies an isolated Docker verification run.

## Status

The first [GridPaths dataset](https://huggingface.co/datasets/NewSonnet/ZetaReplay-ProofSteps) contains 41 source-elaborated proof transitions. The matching [Qwen LoRA adapter](https://huggingface.co/NewSonnet/ZetaReplay-Lean-1.5B) was trained for 20 optimizer steps. In the [matched evaluation](experiments/gridpaths-transfer), it solved two of six near variants versus zero for the base; neither solved any of the six transfer problems.

```sh
python -m unittest discover -s tests -v
python scripts/smoke.py
```

The smoke runner requires Lean 4.36.0 on PATH. The pilot upstream revision and its distinct Lean toolchain are recorded in [the experiment protocol](docs/protocol.md).

## Mathematical discovery

The [conjecture and certification loop](discovery) is a deterministic baseline for an autonomous mathematical researcher. It proposes statements, searches for counterexamples, and records only Lean-checked proofs as certified. The [complement identities experiment](experiments/complement-discovery) produced three verified rediscoveries and shows how witness reuse changes search cost. It did not use or train the adapter. The [cross-family comparison](experiments/cross-family-discovery) tests whether the saved counterexamples help on reversal and step duplication.

The [recursive weight-training pilot](experiments/recursive-weights) updates a small conjecture ranker from Lean-checked discoveries and refutations. Its checkpoint gate promoted the first update and rejected the second. It does not update the released language model.

## What a row represents

A row records the declaration, source byte span, tactic text, and Lean's goals before and after the tactic. The exporter re-elaborates the source file with Lean and refuses files containing elaboration errors or `sorry` diagnostics. This is **source-level replay**, not an assertion that each tactic works in isolation or that pretty-printed goals recover the full Lean context. The dataset builder checks tactic text against the pinned UTF-8 source, keeps compound steps atomic, and rejects exact duplicates across splits.

## Attribution

The mathematics and formal proof are upstream work. ZetaReplay contributes extraction code, trace curation, and the evaluation design. The [community edition](https://github.com/leanprover-community/riemann-hypothesis) provides upstream LICENSE, NOTICE and Mathlib attribution files. A derived release must ship the applicable notices and identify the exact source revision and transformation. No upstream proof files are vendored here.

## Colab training

[Open the pilot notebook in Colab](https://colab.research.google.com/github/EF-Code/zeta-replay/blob/main/notebooks/ZetaReplay_Colab.ipynb).
The base is [Qwen2.5-Coder-1.5B](https://huggingface.co/Qwen/Qwen2.5-Coder-1.5B), pinned in the trainer. The notebook uses a 4-bit base with a LoRA adapter and requires reviewed RH JSONL as input. It does not train on fixtures or publish automatically. Compare the tuned and untuned checkpoint at the same inference precision and proof-search budget.

## Verified mechanism transfer

The [mechanism library experiment](experiments/mechanism-library) mines reusable proof skeletons and a checked auxiliary lemma schema from prior ZetaReplay certificates; 20/20 authored true targets were proved with the auxiliary library versus 15/20 with generic induction. A separate recursive proof-operator experiment composes a previously verified two-input digit-set truncation mechanism into 12/12 fresh 3–5-input universal gap proofs. These are CPU-only scoped mechanism tests, not a new LLM checkpoint or a solution to an open problem. See the [frontier research review](experiments/mechanism-library/RESEARCH.md) and independently rechecked certificate bundles.

## Stateful search on external textbook problems

The [stateful textbook experiment](experiments/textbook-stateful) implements bounded live Lean state snapshots, statement-derived premise retrieval, typed forward application and a persistent exact-context verified proof bank. On 17 previously unused elaborating ProofNet-Verified goals, both generic and expanded policies solved 3; snapshot reuse reduced paired expanded tactic executions by 46.0% across 18 instrumented fresh/regression cases. Five stored proofs passed independent process replay. A separate development bridge recovered 3/4 previously studied cases. The results expose retrieval and decomposition, rather than repeated proof-prefix computation, as the next accuracy bottleneck.

## Typed probes and recursive local proof experience

The [typed textbook experiment](experiments/typed-textbook) adds live type-directed premise checks, recursive proof-tree search, bounded local subgoal reuse, and independent kernel checks of subproofs recovered from failed attempts. On a newly frozen external cohort, the generic, coarse, typed, and recursive policies all proved 2/9 elaborating targets. The failed-branch reuse canary passed and one harvested lemma was exported and independently replayed from an unsuccessful textbook search. These results motivate a learned semantic retriever and utility-based lemma selection, rather than further expanding hand-coded tactic variants.


## Learned premise retrieval and dense indexing

The [neural textbook experiment](experiments/neural-textbook) adds a pinned 67M-parameter LeanStateSearch model and resumable exact dense-index shards. On the previous hint calibration suite, learned reranking moved four nominated premises into the top four versus zero for the symbolic pool ordering. On 16 newly selected elaborating ProofNet-Verified goals, all five matched policies still solved the same two targets; stronger retrieval did not improve proof transfer. A separate real 512-theorem dense-index canary validated exact sharded retrieval, restart behavior and partial-index refusal. The next gate is full-catalog and subgoal retrieval paired with a learned proof-generation policy.


## Learned tactic generation and verification

The [learned-policy experiment](experiments/learned-policy) integrates the frozen 300M ReProver next-tactic model with actual Lean-state observations, bounded best-first search, live-subgoal neural premise reranking, and independent final verification. It tested 116 admissible candidate actions on ten new elaborating textbook targets; 28 applied but none completed a proof, versus one generic reference proof. A supplied-prefix canary and arithmetic checks verified, and the replay extractor audited prior proof transitions without admitting evaluation data to training. This negative result narrows the next gate to stronger contemporary proof-generation models and typed blueprint refinement. See the [component research map](experiments/learned-policy/RESEARCH.md) and [research protocol](docs/RESEARCH_PROTOCOL.md).


## Larger formal proof models

The [frontier proof experiment](experiments/frontier-proofs) implements a whole-proof adapter and typed blueprint verification gate. On three new elaborating textbook targets, the pinned CPU-quantized Pythagoras-Prover-4B and Goedel-Prover-V2-8B each produced zero complete admissible proofs within 640 tokens and 110 seconds per attempt, versus one verified generic Lean proof. The 4B independently verified an arithmetic canary, including a manually lifted auxiliary-lemma graph; a false intermediate theorem was rejected. This budget-constrained pilot identifies long informal plans and incomplete or inaccurate Lean code as bottlenecks, not a general comparison of the full-precision models. See the [research map](experiments/frontier-proofs/RESEARCH.md).

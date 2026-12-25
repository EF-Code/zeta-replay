# Held-out finite-action replay diagnostic (frozen protocol)

This tests the publicly released Qwen2.5-Coder-1.5B LoRA checkpoint without updating weights. The 24 independently authored tasks comprise six each of propositional logic, set relations, lists, and groups. They are disjoint from the 20 RH GridPaths adaptation tasks. They are **held out from adapter training**, not proven absent from base-model pretraining, and do not constitute an independent external prover benchmark.

## Preregistration

- Freeze the 24 task specifications and all 53 states / 212 candidate edges before calling either model. The trusted curated blocks are verified on pinned Lean 4.37.0-rc1 and Mathlib revision `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Only the dependency package search paths are available, not RH's GridPaths artifact.
- Every state has one certified advancing candidate. Seven alternative open continuations are uncovered, not invalid; they end replay without reward. The other 152 distractors were rejected by Lean; 29 canonical continuations and 24 terminal proofs were accepted.
- The public checkpoint is pinned to Hugging Face revision `731b8ec982585adc4f5c8573eb7e5e38263017f9`; the raw table SHA-256 is `693b26bcfe23702fa3e958741ec321abec7495d775a1c1aa63148386845d3fad`.
- For each state, hash a stable task/state identity, shuffle once, and rotate four times. Exactly one canonical candidate appears at each label across the four rotations. Frozen base and adapted policy score **exactly the same** 212 prompts, even when a simulated trajectory would have terminated previously. No generated code is executed. Both models use greedy next-token label scoring with the same base, tokenizer and precision.
- Score 96 complete rollouts (24 tasks × 4 rotations), 212 state decisions, per-family counts, tasks solved under all four rotations and matched episode gains/losses. These repetitions are sensitivity checks, not independent theorems. No model output was examined before freezing the table.
- Controls: uniform expected solve count 10.0195/96, choose-first 11/96, shortest text 8/96, longest text 10/96, lexical token-overlap 10/96. The uniform expected count is analytic; other controls use the actual frozen menus.

The candidate families are intentionally narrow and mostly elementary. Results cannot demonstrate novel mathematics, open-ended tactic generation, or general proof transfer. A disjoint-family gain is evidence about this menu-based selection policy only. A ceiling effect or failure to beat the base is a negative result worth reporting.

## Prior work

- [LeanDojo](https://arxiv.org/abs/2306.15626), especially novel-premises split; [alphaXiv discussion/summary](https://www.alphaxiv.org/en/abs/2306.15626).
- [LeanDojo-v2](https://github.com/lean-dojo/LeanDojo-v2), verified REPL-based interactions.
- [Riemann-8K](https://arxiv.org/abs/2612.32252), verified demonstrations extracted from RH proof states.
- [Released adapter and initial training-only result](https://huggingface.co/NewSonnet/ZetaReplay-Qwen2.5-Coder-1.5B-RL).

To regenerate the table, run `python -m rl_env.heldout_replay --spec experiments/heldout-replay/spec.json --root /path/to/rh --lean /path/to/lean --output /tmp/table.json` with the pinned compiled dependencies. The GPU evaluator is `rl_env/heldout_policy.py`. No GPU results are asserted in this preregistration.

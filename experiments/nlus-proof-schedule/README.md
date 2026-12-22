# NLUS-inspired proof-obligation scheduling: finite simulation

2026-12-22. This is a diagnostic simulation, not Lean execution, a reproduction of LEVER, a proof of NLUS complexity, or a model benchmark.

## Research context

- [LEVER: Adaptive Cost-Aware Proof Search Over AND/OR Graphs](https://arxiv.org/abs/2610.11862) ([alphaXiv](https://www.alphaxiv.org/abs/2610.11862)) motivates using additive realized and predicted cost for partial proofs. Here the deliberately simpler cost_graph arm uses g + sum(h(open obligations)); it does not implement graph sharing, learned value functions or LEVER's full algorithm.
- [Single-Agent Policy Tree Search With Guarantees](https://arxiv.org/abs/1811.10928) and [Levin Tree Search with Context Models](https://arxiv.org/abs/2305.16945), [DeepMind implementation](https://github.com/google-deepmind/levintreesearch_cm), motivate priority g/p. Our synthetic weights are not learned and no theorem from that work is claimed for this cost model.
- [NLUS repository](https://github.com/EF-Code/non-deterministic-levin-search), particularly [snapshot_segments.py](https://github.com/EF-Code/non-deterministic-levin-search/blob/main/snapshot_segments.py), studies staged admission and limited snapshots, charging repeated work. Our deterministic finite analogue uses accumulated synthetic edge cost / cumulative path prior for segment admission. When a segment cannot admit the next edge but a new segment can, it may save the current prefix. Stages double; this is not universal program enumeration, nor a nondeterministic machine. Unlike NLUS's optimized explicit consumed-prefix enumeration, this prototype reconstructs each visited path and is intentionally straightforward.

## Method

Fixtures: 4 families x 16 fixed seeds, all solvable finite acyclic rule systems, each chosen before the search: early choice, expensive prefix before choices, split goals (AND), and misleading priors. An action resolves the first open obligation into ordered child obligations, choosing among rules (OR). Witness is a list of rule indices. A separate verifier replays indices and requires all obligations discharged; negative controls reject malformed/incomplete paths and check a dead graph stays unsolved. The proof is only of an abstract rule system, not mathematical Lean correctness.

All policies receive the same 1200 modeled units, charging synthetic forward edges, root/segment replay, snapshot save (2), restore (1), terminal witness validation (one per step plus one), and per-segment phase overhead (1). Priority policies use root reconstruction when popping path metadata, and charge each candidate transition when admitted to the queue; segmented policies charge transition and reconstruction, plus save/restore. The recursive simulator holds metadata/state objects in ordinary Python; slot counts constrain the explicitly modeled replay checkpoints only, not actual Python memory. No timing or absolute speedup claims. This is a deliberately limited root-replay baseline; cached best-first and shared DFS should be added for real state comparison. No neural inference, toolchain, or kernel was run.

## Results

| Arm | Solved / 64 | Median work, all cases | Median replay, all cases |
|---|---:|---:|---:|
| Greedy h | 64 | 210 | 168.5 |
| Additive cost (LEVER-inspired) | 64 | 245 | 204 |
| Levin g/p | 64 | 216 | 173.5 |
| Staged 0 slots | 54 | 630.5 | 462 |
| NLUS-inspired staged 1 slot | 56 | 371 | 215.5 |
| NLUS-inspired staged 2 slots | 56 | 389.5 | 220 |

Conditional paired comparison: among 54 cases solved by both staged 0 and staged 1, one slot uses lower work 49, ties 1, higher 4. Two slots beats zero 50 and loses 4. All four families and all runs are included in summary/archived results; medians over censored runs are not time-to-solution statistics. Most failures are misleading-prior cases (0 slots 7/16, 1 or 2 slots 8/16); late branching improves from 15/16 to 16/16. More snapshots are not monotonically helpful under modeled copy overhead.

No gain over the simpler best-first family is shown here. The evidence supports testing bounded replay accounting in expensive real proof states, not adopting staged search as default. Next test record real typed Lean transitions, measured reconstruction and copy costs, fixed access to candidate tactics, identical verifier gate, full frontier accounting and independent fresh cohort; compare shared-state/cached baseline before claiming architectural gains.

## Reproduction

```
python -m discovery.nlus_proof_schedule
python -m discovery.nlus_proof_schedule --raw
```

Python 3.12.16, standard library. 384 runs, fixed deterministic fixture seeds, no Lean acceptance. All six policies checked budget accounting and checkpoint slot bounds. The benchmark is a finite toy simulator with no independent theorem corpus; raw records are in this directory.

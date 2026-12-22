# Neural premise retrieval and scalable indexing

The next accuracy gate is learned retrieval, rather than broadening the manual tactic slate. This experiment uses the released [LeanStateSearch](https://huggingface.co/ruc-ai4math/LeanStateSearch2025.3) checkpoint (Tao et al., [arXiv:2501.13959](https://arxiv.org/abs/2501.13959)), with its 66,954,240 parameters frozen. We pin the model revision, verify the published safetensors SHA-256, and implement the normalized mean pooling and context/goal dot-product fusion documented in the [official service](https://github.com/ruc-ai4math/LeanStateSearch/tree/a622f3f44fc940f7b97277fa2499111f785f9440/state-search-be). Lean's elaborator exports actual local variable types and goals; no reference proof is queried. Premise context is rendered as individual introduced variables rather than source binder syntax (the training preprocessing strips binder delimiters); this is a local approximation to the original representation, not a reproduction of the paper's reported benchmark.

## Protocol

- Pinned ProofNet-Verified revision and pinned Mathlib/Lean environment, as in earlier experiments.
- Freeze 18 candidates by deterministic hash before model scoring, excluding the preceding 36, 18, and 12 cohorts and duplicate normalized statements from those cohorts.
- Hold 13 previously nominated hints apart for calibration. Record natural pool coverage, coarse/neural rank, and conditional forced-hint rank solely as a diagnostic. Never inject those hints into a fresh proof arm.
- Three symbolic lanes (64 candidates per lane) form a shared shortlist from the 244,983-row theorem index. Compare the same four-premise width, 64-action budget, and proof planning policy. Both fixed tactic slate and recursive proof tree are tested.
- Count a solve only when the resulting proof script compiles in a fresh Lean process and its axiom dependencies are restricted to the standard permitted set.
- Report excluded targets, score and compute overhead, per-arm verified results, and any disagreement. A pretrained model's ProofNet training contamination cannot be ruled out; these are unseen-by-ZetaReplay targets, not a certified model-training holdout.
- This is shortlist reranking, not full-corpus neural retrieval.

## Results

| Policy | Independently accepted fresh proofs |
|---|---:|
| Generic symbolic search | 2/16 |
| Symbolic shortlist + fixed slate | 2/16 |
| Neural reranking + fixed slate | 2/16 |
| Symbolic shortlist + recursive tree | 2/16 |
| Neural reranking + recursive tree | 2/16 |

All five solved the identical two goals (ProofNet 224 and 122). Two of the 18 frozen candidates did not elaborate and are recorded separately. All 10 successful arm certificates passed separate-process replay; both unique targets also have explicit conventional Lean certificates in the artifact directory. The neural ranker changed the top-four set for all 16 elaborated fresh targets. Two rejected neural attempts did not emit action statistics due to deterministic heartbeat exhaustion; therefore aggregate action counts are not fully matched.

Calibration: seven of the 13 previously nominated premises appeared naturally in the shared shortlist (12 could be exported from the environment). The neural arm moved four to the top four versus zero for the symbolic baseline, improved top-ten placement from four to six, and reduced median conditional rank from 10 to 4. Forced-hint scores are stored separately and are not included in the natural shortlist result. This is retrieval improvement, not proof-transfer improvement. Encoding 2,695 unique premise states and 29 query states took 140.4 seconds on the CPU, including concurrent dense-index work.

The dense catalog contains 152,128 eligible names out of 244,983 exported index rows. Two 256-name shards were built without omissions, then skipped on an identical resumed build. Across this partial 512-vector index, all four same-statement canaries retrieved their exact declaration at rank one; sharded top-ten results matched a monolithic exact dot-product search. A complete-index request correctly refused the partial index. The two shards took 49.0 and 50.8 seconds under concurrent CPU load. Four canary queries are plumbing checks, not generalization or frontier proof results. Full indexing remains outstanding; GPU encoding is the practical next scaling step.

The critical negative result is that improved premise selection alone did not solve any additional fresh textbook targets. Future improvements must address both per-subgoal retrieval coverage and the policy that composes selected premises into verified proofs.

See [summary.json](summary.json) for aggregate metrics, the compressed cohort, screen, premise-state, ranking and full per-arm records, and [dense-validation.json](dense-validation.json) for the exact retrieval canary. Seven focused neural tests and 12 prior engine/mechanism unit tests passed.

## Reproduction

Provision the pinned Lean/Mathlib environment and compile the engine modules following [the stateful experiment](../textbook-stateful). In the same environment compile `discovery/NeuralPremises.lean` to the engine module directory. Install Python 3.12 dependencies: a platform-appropriate PyTorch 2.7.1 wheel and `pip install -r discovery/requirements-neural.txt`. Download the model snapshot at the exact revision in `discovery/neural_textbook.py` (safetensors, tokenizer, configuration and pooling metadata; no executable model code). Then run:

```bash
python -m discovery.neural_textbook \
  --lean /path/to/lean --proofnet /path/to/ProofNet-Verified \
  --modules /path/to/compiled-olean --index /path/to/index.jsonl \
  --model /path/to/pinned-model --out /path/to/experiment
```

Set `LEAN_PATH` to the pinned project's compiled library paths. The three stages (`prepare`, `retrieve`, `evaluate`) can be invoked separately, preserving the same output directory. The cohort is selected before ranking. Each stage emits the actual evidence rather than a performance estimate.

## Scale beyond symbolic shortlists

`discovery/neural_index.py` builds resumable, content-verified FP32 embedding shards over a deterministic catalog of syntactically usable names. With an appropriate CUDA-enabled PyTorch install, the same builder can run on GPU; CPU is the default. A partial index cannot silently pass as complete. Build independent nonoverlapping shard ranges with the same configuration, then search exact dot products over the completed index. No proprietary API or paid GPU run is required by default.

```bash
python -m discovery.neural_index build \
  --index /path/to/index.jsonl --model /path/to/pinned-model \
  --out /path/to/dense-index --lean /path/to/lean \
  --modules /path/to/compiled-olean --shard-size 512 --device cpu
python -m discovery.neural_index search \
  --model /path/to/pinned-model --out /path/to/dense-index \
  --queries /path/to/states.json --k 20
```

For development, use `--max-shards 2`, and `--allow-partial` only if deliberately testing incomplete retrieval. Repeat the build command to resume. A same-statement audit is available with `python -m discovery.audit_neural_index --out /path/to/dense-index --model /path/to/pinned-model --lean /path/to/lean --modules /path/to/compiled-olean` on the 256-name-shard, two-shard canary. The query input is a JSON array of objects with `context` (array of Lean local declaration strings) and `goal` (string). A model lock, catalog hash, and per-shard vector checksums prevent accidental mixing of different model/environment states.

## Frontier development gates

1. Complete and validate the dense eligible catalog. Compare its recall and search cost with the symbolic shortlist on the calibration suite, then freeze a separate transfer cohort; never use calibration hints for fresh proofs.
2. Retrieve separately at recursive subgoal states, not only the introduced root. Retain a finite state/action budget and evaluate actual independent Lean acceptance.
3. Add a frozen pretrained Lean tactic/proof policy as a matched comparator and as a generator paired with the retriever, then collect only verifier-accepted transitions. Compare against the existing Qwen adapter and generic Lean search. Use an appropriately provisioned GPU for larger models; report throughput and compute rather than presenting hypothetical scaling as results.
4. Introduce replay learning with fixed, disjoint train and test families, preserve a fixed budget, and require consistent gains across seeds. Negative results are retained. Evaluate public formal math benchmarks (including a pinned miniF2F test split), novel authored goals and longer proof families separately with clear contamination caveats.
5. Escalate to frontier/open mathematical problems only after reliable transfer, proof-length scaling and independent theorem verification. Search efficiency and retrieval metrics are not substitutes for solving novel mathematics.

No leaderboard or frontier performance claim is supported by this pilot.

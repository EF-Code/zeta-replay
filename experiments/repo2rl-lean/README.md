# Repository-derived Lean reinforcement environment: first validated slice

The purpose of this extension is to compare formal proof behavior, reported reasoning and model measurements as part of ZetaReplay and Applied Machine Hermeneutics. No new project or neural checkpoint is created by this experiment.

## Design

[Repo2RLEnv](https://github.com/huggingface/Repo2RLEnv), pinned at `0c2118b5959aad1294fe693ea49cca63569bef33` (source pyproject 0.10.0), builds Harbor tasks with separate instructions, environment, verifier and oracle. Its [task quality guide](https://huggingface.github.io/Repo2RLEnv/concepts/quality/) emphasizes oracle/no-op controls. Rather than reward a source-code diff or attempt to synthesize a Lean proof using a judge, the new adapter emits a custom Lean task with an exact theorem statement and deterministic kernel-backed success criterion. The original Repo2RLEnv emitter **and static validator** were exercised on five tasks. The only static finding on each is the expected warning that the custom pipeline is not registered. No pipeline-specific upstream validation is implied.

We draw on [LeanDojo](https://arxiv.org/abs/2306.15626) for programmatic Lean proof environments, [Riemann-8K](https://arxiv.org/abs/2612.32252) for proof-derived supervision, and [DeepSeek-Prover-V2](https://arxiv.org/abs/2504.21801) for the distinction between proof examples and verified interactive search. No duplication of their model results is claimed.

The pilot reuses the project's exact pinned RH community source and training-only GridPaths module. Five curated upstream lemmas have simple reference steps, sufficient to validate the environment contract before broadening the grammar. Earlier source declarations are visible as context for later tasks, so these five tasks are **one training group**, never independent evaluation examples. There is no novel-conjecture or transfer claim.

### Episode and reward

- Initial state is a fixed declaration and exact source prefix with actual Lean goal text.
- Actions are a small constrained tactic grammar and an eight-attempt limit. Accepted incomplete proof prefixes are replayed to recover real goals; an invalid action leaves the prior state unchanged.
- Reward 1 only when Lean accepts the exact original declaration, no placeholders are admitted, and the original declared theorem's printed axiom set is contained in the three standard Lean axioms. Valid open or rejected/incorrect steps score 0; unavailable infrastructure and timeouts are separately recorded, not treated as proof failures.
- Each episode can record the externally supplied **reasoning summary**, action, before/after proof state, verifier outcome and reward. A summary is not fed to the verifier and is not assumed to be faithful cognition. Later experiments may align these records with accessible model activations separately.
- Learner-visible proof state and the reference solution are kept distinct; the grader recreates the theorem from a private immutable contract and reads only the submitted action artifact. The local context uses copied Lib.Speed artifacts and pinned Mathlib dependency paths but omits the upstream project's compiled module path. A direct import of the solved GridPaths module failed as intended.
- This is a restricted trusted local pilot, not a security boundary for arbitrary model-generated Lean code. A separate no-network container verifier with only the intended dependency closure must be provisioned and tested before unrestricted agent rollouts or training.

## Verified outcome

| Control | Local fixtures | Upstream GridPaths |
|---|---:|---:|
| Initial incomplete goal observed | 2/2 | 5/5 |
| Original reference proof accepted | 2/2 | 5/5 |
| Wrong/no-op tactic rejected | 2/2 | 5/5 |
| Placeholder and direct target-reference rejected | 2/2 | 5/5 |
| Reference action episode achieves terminal reward 1 | 2/2 | 5/5 |

The source module was built using Lean 4.37.0-rc1, the pinned Lake dependency manifest, and 3,841 downloaded Mathlib cache entries. The build completed 7,711 jobs. The source module itself was built from source; its dependency cache does not constitute an independent full Mathlib rebuild. The complete target import was then excluded from the evaluation search path. All five upstream tasks re-elaborated their own authentic declaration and prior prefix in that restricted context. The local multi-step fixture observes a genuinely changed intermediate goal before solving. Upstream episodes are short, often one compound action; the pilot does not yet establish long-horizon performance.

Repo2RLEnv emitted five local-only Harbor task directories and its static validator reported zero errors and one expected custom-pipeline warning per task. The emitted local oracle patches and bundled Python graders were then exercised without Harbor/Docker:

- empty proof file: 5/5 reward 0;
- original oracle patch applied: 5/5 reward 1;
- altered learner-visible context, same valid proof: 5/5 reward 1 (private contract retained);
- placeholder action: 5/5 reward 0.

A repeat export reproduced the manifest, private contract and reference patch hashes. Six existing dataset tests and four new environment unit tests passed. [Machine-readable results](run.json) retain provenance, goal/diagnostic hashes, reward states and oracle controls; raw upstream proof files and generated task bundles are not vendored. Upstream mathematics is attributed to the RH proof authors and the [community maintenance effort](https://github.com/leanprover-community/riemann-hypothesis). Respect its LICENSE, NOTICE and Mathlib attribution when redistributing derived tasks. No dataset was published.

## Reproduce / next gate

Install the pinned Lean release and use the existing `scripts/run_upstream_pilot.sh` preparation flow or build the same pinned source and Lake dependency closure before running the environment. Set cache locations within the writable workspace, e.g. `MATHLIB_CACHE_DIR` and `XDG_CACHE_HOME`. The source revision and archive hashes are recorded in the run. With absolute paths to Lean and Lake:

```sh
python -m rl_env.pilot --lean /path/to/lean --lake /path/to/lake --upstream /path/to/pinned-rh --workers 2
pip install tomli-w==1.2.0
python -m rl_env.export_repo2rl --repo2rl-source /path/to/pinned-Repo2RLEnv --upstream /path/to/pinned-rh --out /path/to/local-tasks --bootstrap-image local/zetareplay-rh-context:d2b019f
python -m rl_env.bundle_controls --bundles /path/to/local-tasks --upstream /path/to/pinned-rh --lean /path/to/lean --lake /path/to/lake
```

The last two commands create and locally test tasks, **not** a Harbor container. The referenced local image tag is a provisioning contract, not an existing published image. It requires Python, git, a nonroot learner user, Lean at /opt/lean/bin/lean and a trusted /opt/zr-context with the same dependency closure and lean-path.txt. The exporter requests a separate verifier and no-network runtime; enforcement has not been tested because Docker/Harbor runtime was unavailable. The custom pipeline is not a Repo2RLEnv native recipe.

Before training, prepare and independently verify the isolated runtime image, broaden source extraction to real multi-step episodes, freeze theorem-family-disjoint evaluation with dependency and equivalent-statement leakage audits, and measure oracle/no-op and baseline solve rates. Then compare demonstration replay with interactive reward training under the same evidence and budget. Treat emitted rationale, formal proof states and internal measurements as different evidence types, not interchangeable access to hidden reasoning. No model was trained in this phase.

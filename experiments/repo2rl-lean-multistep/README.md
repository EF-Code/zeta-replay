# Multi-step GridPaths proof reconstruction

This extends the initial [five-task Lean-native pilot](../repo2rl-lean) to 20 curated declarations in the same pinned source file. The first five are retained. Fifteen additional declarations include genuine intermediate lemma construction, rewriting, induction and case analysis. All source prefixes are checked against the pinned Git object; namespace and section closure are explicit. Whole nested branch bodies are retained as atomic outer tactic blocks, rather than splitting source lines into syntactically incomplete actions. Own-line proof comments are removed from the reference action stream. The original theorem statements and earlier source declarations are unchanged.

## Verified local audit

| Measure | Result |
|---|---:|
| Pinned upstream tasks | 20 |
| Oracle terminal reward 1 | 20/20 |
| No-op, wrong proof, placeholder, target-reference controls | 20/20 each |
| Full incremental oracle trajectories | 20/20 |
| Multi-action upstream trajectories | 8 |
| Total oracle action transitions | 42 |
| Intermediate open-goal transitions | 22 |
| Longest trajectory | 9 actions |
| Repo2RLEnv Harbor bundles emitted, statically validated | 20 |
| Repo2RLEnv static errors | 0 |
| Emitted private-grade oracle/no-op/context tamper/placeholder controls | 20/20 each |
| Unit tests | 5/5 |

The verifier reconstructs the precise source prefix, checks no placeholders and restricts the printed axiom set to standard Lean axioms. The complete compiled target module is excluded from the local verifier's import search path. All related tasks remain a **single training-only source group**: later prefixes contain earlier source proofs, so these are not independent train/evaluation tasks. Other proof techniques and theorem families still require broader grammar, source selection and leakage audits.

The action representation is backward-compatible with raw single-line tactics. A multiline outer block is serialized as one JSON string per proof.txt line, retaining relative Lean indentation; arbitrary multiline raw artifacts cannot silently become grouped actions. Bounds: at most 16 actions, 4,096 UTF-8 bytes per block and 256 per source line. A conservative lexical gate admits selected mathematical tactic leaders, limits punctuation and nested proof starts, and rejects named forbidden commands, placeholders, metaprogram entrypoints and direct target references. It is **not** a complete Lean syntax parser or a security sandbox for arbitrary code. Production training requires the independent isolated runtime and further verifier/grammar review.

The local Repo2RLEnv emitter and static validator were exercised with the original pinned tool. Every emitted private grader was independently exercised locally using the oracle patch, empty submission, altered learner-visible context (valid submission still scores 1), and placeholder. Custom-pipeline warnings are expected; this does not establish that Harbor container execution is available. Raw upstream goals, proof solutions and bundle contents stay out of the published report. `run.json` stores their hashes, action status sequences, rewards, axioms and source provenance.

## Reproduction

With the same upstream and toolchain preparation as the initial pilot:

```sh
python -m rl_env.pilot --lean /path/to/lean --lake /path/to/lake --upstream /path/to/pinned-rh --workers 3
python -m rl_env.export_repo2rl --repo2rl-source /path/to/pinned-Repo2RLEnv --upstream /path/to/pinned-rh --out /path/to/new-bundles --bootstrap-image local/zetareplay-rh-context:d2b019f
```

No model training or claim of proof discovery occurred.

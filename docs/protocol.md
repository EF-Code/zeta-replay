# Pilot protocol

## Source lock

- Repository: https://github.com/leanprover-community/riemann-hypothesis
- Commit: `d2b019fd1a88c07003e3c33d0c2e890bf5d7190e`
- Toolchain declared at that commit: `leanprover/lean4:v4.37.0-rc1`
- Exclude Mathlib background modules and known adapted Mathlib declarations from RH-only supervision. Mathlib may be used as a proof environment; document which premises are accessible.

Start with a narrow, buildable dependency slice before choosing training modules. Build and run in a disposable worker, since Lean metaprograms can execute during elaboration. Use a pinned Lake manifest. A prebuilt cache can help develop the extractor but does not establish source verification.

## Controls and evaluation

1. **Scope.** Freeze the module assignment and a small set of newly authored transfer lemmas before tuning. Keep all transfer proofs out of the training data and retrieval index. Verify that the evaluation imports cannot expose withheld theorem bodies or equivalent shortcut declarations. The manifest checker catches declared import paths between splits; it does not by itself prove the manifest complete or block equivalent statements.
2. **Arms.** Use the same pretrained checkpoint and the same premise index, tactic budget and time limit for base + retrieval and RH-tuned + retrieval. Include a base-without-retrieval arm to show what retrieval contributes. If resources permit, add a size-matched generic Lean training control to distinguish domain transfer from general Lean practice.
3. **Endpoints.** Report kernel-accepted proof rate on held-out upstream modules and fresh transfer lemmas separately. Record attempted tactics, total time, seeds, failed cases, and the full toolchain. Reject placeholder proofs and new axioms; check admitted dependencies, not just compilation exit status.
4. **Interpretation.** Reconstructing an upstream proof may reflect pretraining or retrieval. Improvement on fresh lemmas is stronger evidence of transfer, not proof of a particular internal mechanism. Check negative controls from nearby topics that do not use the target technique.

## Data packaging

The builder consumes a locked manifest with `source_repository`, `source_commit`, and a `modules` map. Each entry sets `split` (train, validation, test, or context) and `imports`. Entries that yield traces also set `file` and `sha256`. Explicit external trust roots may be declared as context with empty edges; generate and review the actual in-project import closure before a release. Each trace input is named `<Module.Name>.jsonl`.

Keep training traces, original upstream test splits, and newly authored transfer tasks distinct in the release. The model card must name the base model and training configuration and must not call the model proof-trained from scratch.

## First source slice

The first extraction target is `New.Determinant.AuxiliaryForms.GridPaths`, which develops the monotone-path and corner-turn combinatorics used in the determinant argument. The runner obtains the in-project import closure using Lean's parser; Mathlib and other locked dependencies are external context. This is a training-only pilot. It is separate from any holdout, and no transfer result should be inferred from its training loss.

The GitHub Actions workflow uses a standard runner for the CPU trace job. Model training is reserved for Colab. To reproduce the trace job outside Actions with the pinned Lean executable on PATH:

```sh
bash scripts/run_upstream_pilot.sh /path/to/scratch /path/to/new-export
```

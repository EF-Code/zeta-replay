# Prospective partial-suggestion replay

The public preregistration locks 12 previously unscored topology statements from the pinned ProofNet-Verified checkout. After excluding every ProofNet case identifier mentioned in prior experiment/code paths across the frozen origin refs, the previous deterministic textbook sample, unsupported source shapes and unrelated textbook families, the runner sorts the eligible Munkres cases by a fixed salted SHA-256 and takes the first 12. These are original formal statements, not generated variants. Unknown model-pretraining exposure is not ruled out; no model is loaded. The runner uses only source shapes ending in a placeholder and passes no reference proofs, case-specific hints or worked examples to Lean.

Both arms share a frozen general-tactic baseline and the same exploratory `apply?` call on residual cases; neither can accept the latter's proof. Both have one fresh residual attempt with the same 250,000-heartbeat/50-second cap. The control tries generic leaf solvers; replay retains those and can try the first validated simple declaration returned by exploration under the same cap. Main endpoint: paired kernel-accepted counts on the 12 fixed goals; shared baseline successes count for both. Report the two directions of disagreement and resource caps separately. No result changes cohort membership.

## Reproduce

Use a full ZetaReplay clone (preregistered prior commit objects must be present), the pinned public [ProofNet-Verified checkout](https://github.com/marcusm117/ProofNet-Verified/tree/57c4e00534b242138713909050dcaf2162e34c4b), Lean 4.34.0 and the corresponding Mathlib cache as in [the original setup](../textbook-transfer#reproduce).

```sh
python -m discovery.textbook_prospective --lean "$LEAN" --proofnet "$PROOFNET" \
  --manifest experiments/textbook-prospective/manifest.json --out /tmp/prospective-receipt.json
```

A published receipt can omit raw Lean diagnostics. Every accepted attempt retains its tactic and the SHA-256 of its complete generated Lean certificate, recoverable with the pinned source, manifest and runner.

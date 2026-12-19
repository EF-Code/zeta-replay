# Open-subgoal retrieval versus wider root retrieval

This is a prospective CPU-only Lean experiment, not a model evaluation. The [locked statement IDs and source digests](manifest.json) define five topology and nine real-analysis goals from pinned ProofNet-Verified. We excluded previously tracked case IDs (including the former prospective shortlist), the previous deterministic textbook sample, unsupported source structures, and an arithmetic case encountered during source-only review. No reference proof is read by the solver.

Both arms share the same native `simp_all`, `grind`, `exact? +grind`, and `solve_by_elim` portfolio, then the same top-level retrieval. On a residual goal with a supported root proposal, each arm gets one more diagnostic query and one audited proof attempt. The width arm queries the root again with a simplified context and can try up to six distinct root proposals. The depth arm applies the first proposal and queries the first residual goal, then can try the recovered name in its independently audited proof. Each Lean call uses the same 250,000-heartbeat and 50-second caps. Diagnostics never count as proofs. Successful generated proofs are independently replayed, with source and tactic receipts. No model weights are loaded or changed.

Report all preregistered targets, the elaborating subset, shared wins, both directions of disagreement, missing candidates and resource caps. Scope: this comparison is against the specified Lean-native and root-width controls, not LeanHammer or frontier systems.

Use [the pinned dependency setup](../textbook-transfer#reproduce) from a full repository clone with the previously frozen research ref objects. Run:

```sh
python -m discovery.textbook_depth --lean "$LEAN" --proofnet "$PROOFNET" \
  --manifest experiments/textbook-depth/manifest.json --out /tmp/textbook-depth.json
```

Reuse the same output file to resume its verified case prefix with the same runner and manifest. The first admitted proof would fail the kernel audit and is never eligible.

## Result

[Final receipt](results.json) · [Root-application attribution](posthoc-root-attribution.json)

The two matched retrieval arms each proved the same **5/14 registered goals (5/13 scorable)**. Four passed the shared native portfolio; one additional proof (ProofNet 150) used the retrieved `Eq.symm`. That gain is against the first native pass, not an equally resourced native-only control. The independently audited attribution passed with the explicit root application and failed with identical leaf solvers alone. Eight cases yielded a distinct child proposal; no proof required it. One goal did not elaborate with the fixed imports, and one native shared attempt reached its heartbeat cap. No change to production defaults or model weights is justified. The next benchmark should add an equal-slot native-only or pinned external prover arm on a broader new source, without tuning these held-out targets.

# Shortlist width versus applicability reranking

**Question.** Does a larger root premise shortlist improve Lean-accepted proof
yield, and does ordering that same shortlist by applicability add anything?
This is a symbolic search comparison. No model weights are updated.

The index, scoring, lexical tie breaker, tactics and state queue are shared.
The only changes are the number of root candidates and, in the third arm,
their order. All arms have one 250,000-heartbeat / 50-second budget per goal,
including retrieval, probes and search, with the same 16 expansions, depth
five and 64-state frontier. Each arm starts in a fresh Lean process. Arm order
rotates by the source hash. The offline index build is separate.

1. **Top one:** Search with the highest-ranked imported theorem.
2. **Top three:** Search with the first three in index order.
3. **Probed three:** Attempt one focused `apply` per candidate on the root
   state, with at most 4,000 heartbeats per probe and never more than the
   remaining shared budget. A changed, kernel-elaborated tactic state sorts
   ahead of an unsuccessful probe; within successful probes, fewer remaining
   goals comes first, then original rank. No candidate is dropped after a
   failed probe, and successful root applications restore their complete
   saved state instead of rerunning the tactic. Later states use the same
   search rules and carry any shared metavariables together.

Screen statement-only ProofNet-Verified rows at the pinned Lean 4.34.0 /
Mathlib revisions. Use four goals from each of Artin, Axler, Dummit, Herstein,
Munkres and Rudin. Exclude all previous textbook-screen IDs and exercise
siblings, exact normalized statements, and near duplicates with a
deterministic binder-token/sequence similarity screen. This is a lexical
screen, not a guarantee of mathematical independence. Resolve eligibility
by elaboration only, freeze the cohort before invoking any arm, and use no
human proof bodies, hand-picked hints, or theorem names from the held-out
source in the search. A proof counts only after passing Lean and the
existing axiom allowlist.

Report paired wins/losses and solved IDs, budget failures, proof traces and
elapsed time. A newly generated residual state is evidence of a tactic
transition, not evidence that the branch is semantically closer to a proof.
Budget failures can leave the last search phase unobserved.

## Reproduce

Use the dependency setup in the [indexed-retrieval benchmark](../textbook-premise-index/README.md).
Use a Lean wrapper with `exec lean -j1 "$@"` for single-threaded child
processes. Export `LEAN_PATH` as described there. To regenerate the manifest
with the pinned source, pass `--freeze --frozen <new-path>`. To replay the
published manifest:

```sh
python -m discovery.textbook_shortlist --lean "$LEAN_WRAPPER" \
  --proofnet "$PROOFNET" --index /tmp/zr-short-index \
  --checkpoints /tmp/zr-short-pairs \
  --out experiments/textbook-shortlist/results.json
```

Use new empty index and checkpoint locations. Indexed Lean certificates can
be replayed with `ZETA_PREMISE_INDEX` set to the rebuilt index.

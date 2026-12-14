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
   remaining shared budget. A changed tactic state produced by Lean sorts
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

## Result

| Outcome | Top one | Top three | Probed three |
|---|---:|---:|---:|
| Kernel-accepted and axiom-audited proofs | 3 | 3 | 3 |
| Search rejected | 20 | 18 | 18 |
| Heartbeat limit | 1 | 3 | 3 |
| Unsolved: hint moved the state, but search did not close it | 5 | 8 | 8 |
| Median end-to-end wall time in this run | 13.46 s | 15.22 s | 14.55 s |

All arms proved the same three goals: ProofNet-59, -81 and -122. In every
arm, two of those winning paths used a retrieved lemma; ProofNet-59 used
only generic rules. Top-three reached changed states via the third-ranked
lemma on ProofNet-1, -4 and -67 where top-one recorded no hint transition.
None of those additional reached states led to an accepted proof. The
wider arms also hit the cap on two goals that top-one could fully search
without success. The probe changed the execution order on one case,
ProofNet-107, and restored a cached state twice on that case; it did not
close it. With only one observed change in ordering, the result is
evidence about this particular root `apply` probe, not reranking in general.
We make no cross-cohort claim about the earlier textbook benchmark.

The next test should keep the cheap top-one default, get one new premise
from a stuck residual goal, and compare against keeping the original
premise under the same budget. See [the ERH research note](../../docs/erh-proof-strategies.md)
for a separate proof-planning test inspired by the manuscript.

Validation: 95 Python tests (19 optional skips); the Lean state-search
fixture exercised reordered and restored probe states and rejected
incompatible shared witnesses.

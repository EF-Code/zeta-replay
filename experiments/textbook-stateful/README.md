# Stateful proof search on independent textbook goals

This experiment puts the verified mechanism library on an external benchmark, using ideas from AlphaProof Nexus's shared subgoal work, Nodus's fixed-state snapshots, and the earlier ZetaReplay application diagnostic. It is CPU-only: no neural inference or training, no change to the Qwen adapter.

## Source and frozen protocol

ProofNet-Verified at [57c4e00534b242138713909050dcaf2162e34c4b](https://github.com/marcusm117/ProofNet-Verified/tree/57c4e00534b242138713909050dcaf2162e34c4b), Lean 4.34.0, Mathlib commit `5ed2965256430c3649e86755f9576b54eca72435` from the pinned Lake manifest. Only statement-only files in `proofnet-verified-latest` were used. No reference proof bodies or natural-language solutions were provided to the solver. The import replacement and source-wrapper eligibility rules match the earlier [textbook intervention](../textbook-transfer). Three targets per textbook were selected by a new frozen SHA ordering, excluding the 36 previously studied case IDs and exact whitespace-normalized duplicate statements. Semantic equivalence across textbook editions and model pretraining were not audited; this is not a complete ProofNet score.

The frozen list has 18 fresh targets (17 elaborated, one excluded during elaboration) and four prior regression targets (all elaborated). The latter are explicitly **not independent**; they have already been studied and receive their earlier manually selected hint. Fresh targets receive only up to two automatically ranked theorem names. All search arms see the same statement and prelude; query axioms occur in disposable retrieval/screening processes only, never in a proof attempt.

The exact cohort hash is `39f49d7e8505e3b474e485b3fa121ba616e535d00fb1ce52b632ba615222c6d7` (see machine-readable artifacts for authoritative hashes). No target scoring from the interrupted preflight was retained; a canary exposed a name-hygiene problem and the engine was fixed before the final run. The same frozen source cohort, query and ranking outputs were retained.

**Attribution:** statement-derived records originate from [ProofNet-Verified](https://github.com/marcusm117/ProofNet-Verified), licensed under Apache-2.0; [upstream license](PROOFNET-LICENSE) accompanies the derived subset. Modifications: selected/stratified case subset, statement extraction and fixed imports, structural premise retrieval, proof plans, and benchmark records. No upstream proof bodies are included.

## Components

- `ProofIndex.lean`: export conclusion and whole-type constant features of imported declarations. The index contains 244,983 theorem statements, not theorem proof values. The Python ranker filters public identifier names and weights shared rare conclusion symbols and whole-type symbols. The 110 MB index is reproducible, not checked into Git.
- `ProofSearch.lean`: actual Lean tactic-state snapshots (`Tactic.saveState` / `SavedState.restore`). A bounded least-recently-used cache stores exact successful tactic-prefix states within one theorem. The root state is retained separately. Reusing an identical prefix is legitimate for the fixed environment and deterministic tactic slate. Raw elaborated goal/context digests are diagnostic only: no cross-theorem merging or claims of safe alpha-equivalence. A separate optional failed-prefix cache is used in canaries only, not the textbook comparison. Resource-exhaustion failures are not cached as reliable failures.
- `zr_forward`: specialize a retrieved theorem by bounded typed local-term matching and typeclass synthesis, reject unresolved expression metavariables, and introduce the derived proposition. Proof paths can then destruct it and apply its witness/equality. The tactic is a restricted deterministic implementation, not a general proof planner.
- `stateful_textbook.py`: fixed plan library, three paired policy arms, independent re-elaboration of the winning plain tactic sequence. Winning proofs require exact statement preservation, no admissions, and the existing axiom allowlist.
- `proof_bank.py`: persist a successful proof path under the exact prelude/statement/source hash and environment/engine/driver lock. Load in a separate process and recheck the proof. A matching key is never a substitute for Lean verification. The bank does not yet generalize proofs across different statements or mark search exhaustion as a counterexample.

## Controls and results

Generic: fixed ordinary tactics including `simp_all`, `omega`, `solve_by_elim`, `exact?`, `grind`. Expanded: the same generic slate plus typed forward application, rewriting, witness/equality handling and retrieved/user-supplied premise candidates. Expanded restart and expanded snapshots use the **identical** slate with 0 and 2 retained snapshots, respectively, a cap of 64 tactic actions, 200,000 Lean heartbeats, 4096 recursion depth, and a 30-second process limit. Rechecking a successful proof is extra work recorded separately. The action cap is not equal wall time or process-memory consumption. Candidate tactic actions have unequal costs. Both expanded arms may reach different positions in the slate under the cap.

| Cohort | Generic | Expanded restart | Expanded snapshots |
|---|---:|---:|---:|
| Fresh elaborating textbook targets | 3/17 | 3/17 | 3/17 |
| Previously studied regression targets with supplied hints | 0/4 | 2/4 | 2/4 |

The three verified fresh proofs are ProofNet 41 (normality of intersection), 245 (image of center under a surjective homomorphism) and 164 (continuous image of closure subset). The latter two use ordinary library search. ProofNet 41 is also found by explicit application of the automatically retrieved `Subgroup.normal_iInf_normal`. Thus there is **no fresh solve-rate gain** here.

Prior-regression cases 17 and 352 were accepted by the expanded policy. In particular, the earlier application diagnostic failed on 17 even with the supplied premise; typed ground specialization, destructing the unique witness, and applying the function equality to an input converted it into a proof. This is prior-regression evidence only.

### Repeated work

Among 18 cases where both expanded searches emitted statistics (14 fresh, all four regression), independent root replay executed 960 tactic actions and the bounded snapshot engine executed 518 (46.0% fewer). On the 14 fresh paired cases, 776 versus 404 actions (47.9% fewer). Both expanded arms have the same verified solve count; three cases lacked paired statistics because of process/heartbeat exhaustion and are not used for work-ratio evidence. All 21 elaborated problems remain in the solve-rate denominator. Single-run aggregate per-process times for the 18 instrumented pairs were 208.30s versus 187.55s, under concurrent worker scheduling; this is not a stable latency benchmark. Peak saved states never exceeded two, excluding the root state. Native memory and snapshot bytes remain unmeasured.

Controlled canaries separately demonstrate exact state reuse (6→4 actions, same result), a tight action-cap case where restart cannot reach the winning plan but snapshots do, and reliable failed-prefix skipping. A false-goal and admission control reject. Four Python unit tests passed.

### Persistent verification

The bank contains five verified target proofs: three fresh and two prior-regression. The separate `proof_bank.py` run loaded the serialized bank, re-derived the exact source keys and independently rechecked all five. It does not accept failed, changed-context, or edited-statement entries. This is a functional first step toward persistent proof experience, not a learned reusable subproof library yet.

### Development-only proof-bridge experiment

Extract pattern classes (local witness, association simplification, existential destructuring, rewrite) from **already published** worked controls, erase their identifier choices, and apply the same generic bridge slate to four previously studied regression cases. A new `zr_local_witness` operator selects a type-compatible local existential witness by index. The bridge policy proved 3/4 (17, 184, 352) with kernel checking; case 30 remained unsolved. Because some cases supplied the worked controls, this is development/regression, not held-out transfer. No bridge results are mixed into the fresh benchmark score.

## Reproduction

Use the exact ProofNet checkout above and Lean 4.34.0. From the ZetaReplay root, set `PROOFNET`, `LEAN` and `MOD` (an absolute writable build directory). Use the fixed modules of the previous protocol:

```sh
modules=$(python -c 'from discovery.textbook_transfer import MODULES; print(*MODULES)')
(cd "$PROOFNET" && lake exe cache get $modules)
export LEAN_PATH="$(cd "$PROOFNET" && lake env printenv LEAN_PATH)"
export MOD
mkdir -p "$MOD"
"$LEAN" -o "$MOD/ProofSearch.olean" discovery/ProofSearch.lean
"$LEAN" -o "$MOD/ProofIndex.olean" discovery/ProofIndex.lean
LEAN_PATH="$MOD:$LEAN_PATH" "$LEAN" -o "$MOD/ProofBridge.olean" discovery/ProofBridge.lean
python - <<'PY'
from discovery.textbook_transfer import IMPORTS
import os
from pathlib import Path
p=Path(os.environ['MOD'])
(p/'Index.lean').write_text('import ProofIndex\n'+IMPORTS+'\nzr_export_index "'+str(p/'index.jsonl')+'"\n')
PY
LEAN_PATH="$MOD:$LEAN_PATH" "$LEAN" --root="$MOD" "$MOD/Index.lean"
python -m unittest discover -s tests -p test_stateful_textbook.py -v
python -m discovery.stateful_canaries --lean "$LEAN" --modules "$MOD" --out /tmp/zeta-canaries
python -m discovery.stateful_textbook --lean "$LEAN" --proofnet "$PROOFNET" --modules "$MOD" --index "$MOD/index.jsonl" --out /tmp/zeta-textbook --workers 4 --top 2 --cap 64
python -m discovery.proof_bank --lean "$LEAN" --proofnet "$PROOFNET" --modules "$MOD" --bank /tmp/zeta-textbook/proof-bank.json --out /tmp/zeta-bank-recheck
python -m discovery.bridge_textbook --lean "$LEAN" --proofnet "$PROOFNET" --modules "$MOD" --out /tmp/zeta-bridge
```

Export `MOD` for the Python snippet. The runtime index and Mathlib cache can require substantial disk space. The indexed cache, Lean toolchain, and raw benchmark source repository are not bundled.

[Compact summary](summary.json) · [Full frozen cohort](cohort.json.gz) · [Screened queries](screen.json.gz) · [Retrieved premises](retrieved.json) · [Full outcomes](results.json.gz) · [Proof bank](proof-bank.json) · [Independent replay](persistent-replay.json) · [Canaries](canaries.json) · [Bridge development](bridge-results.json).

## Retrieval calibration on prior studied hints

A separate diagnostic re-ranks only the 13 **previously nominated human hints**, not the fresh proof results. Eleven named premises appeared as theorem declarations in the imported index. The baseline title-independent score placed none of those 11 in the top 10 (median rank 492); whole-type weighting retrieved 2/11 in the top 10 (median 374), and adding a simple identifier-token feature to whole-type weighting retrieved 3/11 (median 257). These are ranks on old development examples, not proof acceptance or a validated fresh ranking improvement; the earlier hint set itself was not sufficient on every target. See [calibration](calibration.json) and run `python -m discovery.calibrate_retrieval --lean "$LEAN" --proofnet "$PROOFNET" --modules "$MOD" --index "$MOD/index.jsonl" --out /tmp/zeta-retrieval-calibration`.

## Next research gate

The limiting factor has moved to retrieval and nontrivial decomposition, not prefix replay. Improve type-role-sensitive retrieval and goal decomposition, including a support-only calibration on older nominated hints. Use a new frozen textbook cohort for promotion; do not feed these fresh evaluation proofs into training. Add true subgoal extraction from failed attempts with independently closed proof terms, state equivalence guards, a growing library of typed mechanisms, and ultimately a controlled learned policy. This is progress toward ZetaReplay's architecture, not a claim of autonomous mathematical research or exponential theorem-solving speed.

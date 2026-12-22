# Typed premise retrieval, recursive proof planning and hindsight audit

This iteration tests a specific hypothesis raised by the [stateful textbook experiment](../textbook-stateful): can actual type-directed application, recursive decomposition, or local subproof reuse improve the solve rate on independent textbook targets? All experiments are CPU Lean; no neural weights were trained.

## Frozen external benchmark

ProofNet-Verified revision `57c4e00534b242138713909050dcaf2162e34c4b`, Lean 4.34.0, Mathlib `5ed2965256430c3649e86755f9576b54eca72435`. Twelve candidate targets were frozen by a new hash order (two per six textbooks) before proof scoring. The parser excludes the earlier 36-case cohort, the preceding 18 fresh targets, and exact whitespace-normalized duplicate statements from those cohorts. Nine of twelve statements elaborated with the previous fixed selective Mathlib imports; three were excluded at preflight, not counted as successful proofs. The cohort is a small external subset, not a full ProofNet score and not a semantic duplicate/pretraining audit.

The exact frozen cohort SHA-256 is `dec937e9a2c1b43ea28624f8293e514f6276494443b9e2bb7b9ea15a8ebbe6c1`. A partial preflight run exposed a heartbeat configuration issue: changing Lean options does not set Core.Context's actual maximum heartbeats. The implementation was corrected to set the raw Core limit explicitly before the final run; one preflight target had solved identically in all three arms. The unchanged frozen cohort and candidate pools were reused; no target-specific tuning was performed on that result.

Statement-derived data come from [ProofNet-Verified](https://github.com/marcusm117/ProofNet-Verified), distributed under the accompanying [Apache-2.0 license](PROOFNET-LICENSE). Modifications include subset selection, import replacement, ranking, proof plans and independent checks. No upstream solution bodies are provided to any arm.

## 1. Broad retrieval + live type probes

The imported index contains 244,983 theorem statement types. Three lexical/type-symbol lanes each select up to 16 theorem names: conclusion alignment, whole-type plus name features, and name-dominant features. Reciprocal rank fusion creates a shared broad pool of 25–39 distinct candidates per target.

For each candidate `TypedPremises.lean` restores the exact root tactic state, probes direct application and typed forward specialization to local hypotheses, and records remaining goals after cheap `assumption`/`rfl` closure. It also probes each branch after a supported top-level conjunction/iff split. A probe uses an explicit local 5,000-user-heartbeat limit plus a finite slate and 45-second process limit; the ranking stage is separately charged. A partial application is **not a proof**. Raw goal changes and overlap are heuristic ranking signals only. Closed direct/forward probes get priority, then progressing applications, then potentially relevant forward facts. The root state is restored and the probe deliberately exits without a certified theorem.

All proof-search arms use the same executor with at most two retained prefix snapshots, 64 tactic actions and 200,000 user heartbeats per target, 30-second process limit. The coarse and typed shortlists each contain four candidates drawn from the **same** broad pool and are executed with the same plan templates. Generic has no extra retrieved names. Winning tactic sequences are independently replayed in fresh Lean processes with the strict existing axiom allowlist.

| Arm | Verified fresh goals | Tactic executions (9 targets) |
|---|---:|---:|
| Generic | 2/9 | 86 |
| Coarse four-name shortlist | 2/9 | 246 |
| Type-probed four-name shortlist | 2/9 | 255 |

The two targets solved by all arms were ProofNet 199 and 150. The typed shortlist changed on five of nine targets. Of 646 root/branch probe records, 30 root probes were applicable; none closed the full goal or a probed branch under the cheap closure policy. Ranking took approximately 31.7 seconds summed across the nine target processes including split probes. It did **not** improve the solve rate. The coarse pool lacks enough useful globally relevant premises, and many forward-compatible facts are irrelevant.

## 2. Recursive proof trees and bounded local proof experience

`RecursivePlanner.lean` introduces bounded recursive search rather than treating a complete proof as a flat list of alternatives. It closes easy goals, applies rules, decomposes into at most three children, recursively solves each, and backtracks on failure. An explicit proof-tree recipe is generated for a separate process replay. The search charges actual attempted actions (cap 64), maximum branch depth 4, bounded per-action and total heartbeat checks, and a 45-second process cutoff. The optional bank has eight entries. It stores a closed proof term and its tactic recipe for an exact local context/target key within the current theorem, even when a later sibling fails. A hit is type-checked in the current context; the resulting entire proof is re-elaborated and kernel-checked. Neither failed searches nor incompatible contexts certify a statement. The bank is **not** shared between held-out theorem targets.

| Recursive arm on the same 9 targets | Verified goals | Instrumented tactic executions | Harvests | Hits |
|---|---:|---:|---:|---:|
| No local bank | 2/9 | 394 | 0 | 0 |
| Eight-entry local proof bank | 2/9 | 394 | 5 | 0 |

One case in each arm had no complete instrumentation; it remains in the solve-rate denominator and is excluded from action sums. No real-textbook cache hit occurred, so no empirical claim of proof reuse improving this solve rate is justified.

The [hindsight canary](hindsight-canary.txt) deliberately tries a bad decomposition that solves one child and fails another. A locally type-checked successful child is reusable when a later valid decomposition reaches the same local goal. On this artificial example the bank reduced 14 to 11 attempted actions (one hit), and both generated plans were identical to the separately checked ordinary proof, with no axioms. This validates the mechanism, not its general utility.

### Certifying subproofs even when the target fails

The local bank harvested subproofs while the full ProofNet 6 and 272 targets remained unproved. `HarvestAudit.lean` attempts to close each cached term over only its actually used root-context variables, rejects dependence on the unsolved target's recursive local binder, rejects unresolved metavariables and free variables, and runs the Lean kernel on a separate theorem declaration in an isolated environment with an axiom allowlist. Nothing is added to the active attempt's environment. A separate process attempts re-elaboration of the exported theorem type and term.

Two trivial local lemmas passed isolated kernel checking. One, non-unit zero over `Nat`, passed separate-process export/replay with only `propext`. The other was a nonmembership fact for an empty finite set over `ZMod p`; the kernel check passed, but the pretty-printed term failed independent re-elaboration because implicit application structure was not preserved. It is **not** promoted into the portable proof library. The earlier delaboration attempt omitted explicit arguments; explicit printing did not completely solve the issue. Neither lemma is novel or solves its originating target. The guard against assuming the original unsolved theorem is essential.

## 3. Native state-adaptive retrieval (development only)

After observing the initial results we added `AdaptivePlanner.lean`, which uses Lean's existing `libSearchFindDecls` discrimination-tree candidate provider and `mkLibrarySearchLemma` at the **current** recursive goal, including Iff direction modifiers. This is reuse of Lean's own library-search technology rather than a new neural retriever. It is tested on the same nine problems for development, not an independent benchmark.

The adaptive variant solved 2/9, unchanged, with nine harvested terms (no observed cache hits). The candidate actions, recursive budget and branch ordering are recorded in source. An independently replayed adaptive proof may rerun the deterministic native-candidate tactic in the pinned environment; a proof recipe is not a portable theorem-term artifact by itself.

## 4. Decision and next accuracy gate

The experiments separate verified infrastructure progress from accuracy. More hand-authored tactic variants and small lexical pools have reached a plateau. Prioritize a learned semantic premise retriever evaluated on a held-out query/lemma set, followed by typed re-ranking and recursive proof search with the same budget. The [LeanStateSearch 67M-parameter premise encoder](https://huggingface.co/ruc-ai4math/LeanStateSearch2025.3) is a modest local candidate, while [LeanSearch v2](https://github.com/frenzymath/LeanSearch-v2) offers a more expensive pretrained-embedding and reranking reference. The public LeanStateSearch test endpoint returned HTTP 503 on a benign availability probe; no benchmark results were obtained from that service. Use pinned local model weights and Mathlib version, and audit premise availability before proof search. Avoid treating successful benchmark replay or duplicated near-copies as training evidence.

Next measurable goals: improve top-k premise recall on the thirteen old development hints without tuning on the fresh theorem set; test on a newly frozen independent external cohort; compare with generic Lean and the same verifier/compute budget; select reusable harvested lemmas by measured utility, not count. Only then train a new Qwen proof policy from the source/discovery corpus. No claim of model-weight improvement, arbitrary theorem-solving, exponential speed, or novel mathematics follows from this iteration.

## Reproduce

Set up the pinned toolchain and imports as in [the preceding stateful experiment](../textbook-stateful/README.md). Set and export `MOD` to an absolute build directory, `LEAN` to the 4.34.0 executable, and `PROOFNET` to the pinned checkout; set `LEAN_PATH` from its Lake environment. Build the earlier ProofSearch/ProofIndex/ProofBridge modules and theorem-statement index. Then:

```sh
export LEAN_PATH="$MOD:$LEAN_PATH"
"$LEAN" -o "$MOD/TypedPremises.olean" discovery/TypedPremises.lean
"$LEAN" -o "$MOD/RecursivePlanner.olean" discovery/RecursivePlanner.lean
"$LEAN" -o "$MOD/HarvestAudit.olean" discovery/HarvestAudit.lean
"$LEAN" -o "$MOD/AdaptivePlanner.olean" discovery/AdaptivePlanner.lean
python -m unittest discover -s tests -p test_typed_textbook.py -v
"$LEAN" discovery/HindsightCanary.lean
python -m discovery.typed_textbook --lean "$LEAN" --proofnet "$PROOFNET" --modules "$MOD" --index "$MOD/index.jsonl" --out /tmp/zeta-typed-confirm --width 4 --per-lane 16 --cap 64
python -m discovery.recursive_textbook --lean "$LEAN" --modules "$MOD" --typed-results /tmp/zeta-typed-confirm/results.json --out /tmp/zeta-recursive-run --cap 64 --depth 4
python -m discovery.audit_harvests --lean "$LEAN" --modules "$MOD" --recursive /tmp/zeta-recursive-run/recursive.json --out /tmp/zeta-harvest-audit
python -m discovery.adaptive_textbook --lean "$LEAN" --modules "$MOD" --typed-results /tmp/zeta-typed-confirm/results.json --out /tmp/zeta-adaptive-run
```

[Compact summary](summary.json) · [Frozen cohort](cohort.json.gz) · [Screen](screen.json.gz) · [Shared candidate pools](pools.json.gz) · [Typed/coarse full results](results.json.gz) · [Recursive results](recursive.json.gz) · [Harvest audit](harvest-audit.json.gz) · [Adaptive development](adaptive-development.json.gz)

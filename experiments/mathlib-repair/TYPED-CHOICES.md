# Verified proof choices and residual search

All experiments use the previous repair pilot's Lean and Mathlib v4.36.0
pin. Probes are inserted before the original theorem. The reference proof
is replayed and axiom-audited to establish a positive control, but the
candidate generator and models never see it. Source-disjoint cohorts are
not guaranteed disjoint from the base model's pretraining.

## Exploratory results

| Cohort | Goals | Any verified one-step progress | Any one-step closure |
| --- | ---: | ---: | ---: |
| Repair pilot (four existing modules) | 24 | 23 | 0 |
| Transfer (List.TakeDrop, Finset.Card, Set intervals) | 21 | 19 | 0 |

A one-step shortlist contains at most three well-typed changing applications
or structural tactics plus a no-op control. It can include redundant actions
and regards any changed residual state as progress, not necessarily a
better state. Earlier local declarations are prioritized by name tokens;
this does not use the reference proof or retrieve over the whole library.
The transfer arm separately checks suggestions emitted by bounded
`exact?`; it added no closures.

On the 24-goal repair cohort, a bounded residual solver closed zero
proofs on 66 checked branches, including the direct solver. A control
exercised both successful and stuck residual proofs to check the harness.

On the 21-goal transfer cohort, a broader, 870-branch portfolio found an
axiom-audited proof on **11** goals, including the **2** that close with
the direct solver. The exhaustive portfolio is an oracle ceiling, not a
cost-matched ranking result. It solves 5/5 List, 6/8 interval, and 0/8 Finset
cardinality goals. Extensionality and reverse rewrites accounted for
most of the gain. The same residual solver is used with and without a
prefix under the same per-probe heartbeat bound; the portfolio tries more
probes, so total compute differs.

## Reproduction

Use the setup and pin in README.md, then obtain the caches for the modules
listed in the relevant coverage receipts. Run the following from this
directory. Set `MATHLIB` and `LEAN` to the pinned checkout and binary,
and `LEAN_PATH` from `lake env printenv LEAN_PATH` inside Mathlib.

```sh
python typed_choices.py --mathlib "$MATHLIB" --lean "$LEAN" --out /tmp/zr-pilot
python typed_choices.py --mathlib "$MATHLIB" --lean "$LEAN" --out /tmp/zr-transfer --cohort transfer --with-exact
python rollout_choices.py --mathlib "$MATHLIB" --lean "$LEAN" --out /tmp/zr-pilot --choices /tmp/zr-pilot/choices.json
python structural_choices.py --mathlib "$MATHLIB" --lean "$LEAN" --out /tmp/zr-transfer --choices /tmp/zr-transfer/choices.json
python -m unittest -v
```

Receipts are in `data/typed-choices`; larger JSON files use gzip.
These runs do not modify model weights.

## Finset cardinality: reference-prefix oracle and transfer

On the original eight cardinality goals, the same seven bounded native
tactics were tried directly and after the earliest valid proper prefix of
each Mathlib reference proof. The full proof is never included in the
prefix. The direct portfolio solved **0/8**; the reference-prefix
portfolio solved **2/8**, with individual successes from `exact?`,
`aesop`, `simp_all` or `grind`. Even with the supplied correct starting
move, six goals remained open. These are diagnostic ceilings under the
specified tactics, not model scores.

A goal-text-routed Finset lemma list was then tested on eight early
declarations from five different Finset modules. Neither direct search
nor the first routed action plus its residual solver closed a goal.
No routed application advanced a goal, and the bounded oracle over all
candidate actions also closed **0/8**. The cohort includes nonemptiness
and set-equality goals with cardinality hypotheses, as well as goals
whose target explicitly mentions cardinality. This result limits a
naive name/operation router, not all Finset retrieval methods. The next
revision should query scoped elaboration and route by goal relation and
hypothesis type rather than names or text alone.

```sh
python cardinality_oracle.py --mathlib "$MATHLIB" --lean "$LEAN" --out /tmp/zr-oracle
python scoped_cardinality.py --mathlib "$MATHLIB" --lean "$LEAN" --out /tmp/zr-oracle
```

A separate scope-only Lean probe resolved each routed declaration before
trying it on the goal. Of 22 candidates, **8** named an unavailable lemma;
the other **14** were in scope but did not apply. The scope probe does
not require the lemma's conclusion to match the target. Raw diagnostics
are in the router-audit receipt.

## Frozen one-choice comparison

The exploratory transfer results were used to define a four-choice menu:
direct search, extensionality, simplification, and the first admissible
reverse rewrite (or congruence if none was admissible). The menu is a
post-hoc diagnostic on the same 21 goals, not a fresh transfer benchmark.
For each goal we rotated all four options, once at every label and
position. The base and frozen adapter scored the same single-token
choices under matched conditions (CPU bfloat16, batch size 2, no
generation and no updating). The response was always a single choice.
Report counts across rotations descriptively; the independent unit for
uncertainty is the goal, not the rotation.

| Policy | Closed across 84 positions | Expected closes over 21 goals |
| --- | ---: | ---: |
| Direct solver | 8 | 2 |
| Uniform choice | 10 expected | 2.5 expected |
| Frozen Qwen base | 4 | 1 |
| Frozen ZetaReplay adapter | 2 | 0.5 |
| Always extensionality | 28 | 7 |
| Four-choice oracle | 28 | 7 |

The adapter minus base effect is **−2.4 percentage points**. The paired
goal-bootstrap interval was **−7.1 to +2.4 points**. No ranking benefit
is established; both models were worse than the uniform expectation on
this menu. Extensionality matched the oracle on this diagnostic, but
the earlier success of the tactic did not justify assuming transfer to
a different source family. The Finset cardinality menu had no winning
choices, so no ranker could fix those eight goals.

```sh
gzip -dc data/typed-choices/transfer-choices.json.gz >/tmp/zr-transfer-choices.json
gzip -dc data/typed-choices/transfer-structural.json.gz >/tmp/zr-transfer-structural.json
python structural_menu.py --choices /tmp/zr-transfer-choices.json --trials /tmp/zr-transfer-structural.json --out /tmp/zr-menu/choices.json
python rank_choices.py --choices /tmp/zr-menu/choices.json --base /path/to/base --adapter /path/to/adapter --out /tmp/zr-menu --arm shortlist --batch 2
```

## Scope-aware retrieval: application versus rewriting

On the same eight transfer states as the surface router, ZetaReplay's
existing type-symbol ranker returned 33 theorem candidates in scope
across seven states. Both retrieval and replay run after the same
`intros` step, and replay verifies the original goal snapshot is
unchanged by the added tactic import. The augmented direct baseline
(`intros` plus the residual solver) closed **0/8**. All 33 direct
applications were rejected. Trying both rewrite directions on the same
candidates yielded **2/8** changed states and **0/8** proofs, even with
oracle selection from all 66 rewrite trials. Both productive rewrites
unfolded `Finset.image` on product-projection goals. Rewriting cost
twice as many candidate probes as direct application, so the result
identifies a useful move class, not a cost-matched efficiency gain.

The retrieved results include generated equations and congruence lemmas,
many irrelevant to the target. The next diagnostic should retrieve by
conclusion relation and matching head expression, preserve useful
equations for rewriting, and evaluate their residuals on new sources.
The production ranker is unchanged by this probe.

```sh
sh build_rank_probe.sh /tmp/zr-rank-oleans
export LEAN_PATH="/tmp/zr-rank-oleans:$LEAN_PATH"
python typed_cardinality.py --mathlib "$MATHLIB" --lean "$LEAN" --results /tmp/zr-oracle/scoped-cardinality.json --out /tmp/zr-typed
python typed_cardinality.py --mathlib "$MATHLIB" --lean "$LEAN" --results /tmp/zr-oracle/scoped-cardinality.json --out /tmp/zr-typed --action rewrite
```

## Conclusion-relation filter on new sources

The same type-symbol score and at most eight candidate names were used
with and without a syntactic conclusion-relation filter. The filter
requires an exact match of outer constant heads after introducing
binders. It is a cheap search heuristic, not Lean unification. Both
rankers ran in the same original theorem contexts on ten proofs from
five previously unused Finset modules (Grade, Slice, Finsupp, NAry,
Lattice.Fold). The target declaration itself was outside scope; all
original proofs replayed independently as controls.

Unfiltered retrieval offered 72 candidate applications and covered all
10 goals. Relation filtering offered 38 applications and covered only
5. Neither ranker provided a changing application or a proof, even with
oracle selection over the whole shortlist. The direct residual solver
closed 1/10. The relation gate alone therefore removed coverage without
improving proof yield. These are bounded-scope results for this cohort,
not a claim that goal-directed type checking is unhelpful in general.

```sh
python build_head_probe.py /tmp/zr-head-oleans --lean "$LEAN"
export LEAN_PATH="/tmp/zr-head-oleans:$LEAN_PATH"
python head_gate_transfer.py --mathlib "$MATHLIB" --lean "$LEAN" --out /tmp/zr-head-results
```

## Reference-prefix diagnostic on the fresh cohort

On the same ten goals, the residual solver closed **1/10** from the
original state, and **6/10** after the earliest checkable incomplete
prefix of the original Mathlib proof. All ten had a valid prefix.
Trying any of the 16 admissible prefixes did not add a rescue beyond
the earliest prefix. All five newly closed goals began with an ordered
`rw` list containing two or three rewrites. This exposes an actionable
gap with the tested retrieval policy, which tries one `apply` at a
time, and with scores that judge each lemma in isolation. It does not
show a learned tactic can find the reference prefix, and it does not
isolate whether every rewrite in those lists is required.

```sh
python prefix_transfer.py --mathlib "$MATHLIB" --lean "$LEAN" --out /tmp/zr-head-results
```

### Which rewrites were necessary?

For each of the five oracle rescues, Lean checked every nonempty
order-preserving subsequence of the original opening rewrite list,
then ran the unchanged residual solver (27 probes). A single rewrite
was enough on **3/5**. One goal needed **2**, and another needed **3**,
within their respective reference lists. There may be separate shorter
proofs outside those lists. These results distinguish two concrete
targets: locating one useful rewrite, and composing rewrites that
only become applicable after an earlier step. They are not retrieval
scores because candidate terms and directions came from Mathlib.

```sh
python rewrite_prefix_ablation.py --mathlib "$MATHLIB" --lean "$LEAN" --prefix-results /tmp/zr-head-results/prefix-transfer.json --out /tmp/zr-head-results
```

## Native rewrite-search baseline

Native Lean `rw?` was allowed zero, one, two, or three successive
greedy calls on the same ten goals, each followed by the same residual
solver under the same enclosing heartbeat limit. It was given no
reference lemma names. One call changed all ten displayed states,
but every depth still closed only the same **1/10** as the direct
solver. After two calls, **6/10** displayed states matched their
original state again, even though those states had changed after one
call. Treat this as observed state repetition, not proof that every
case used an exact inverse lemma. Merely increasing sequential greedy
depth is not a substitute for ranking alternative states and preventing
loops. The experiment does not evaluate beam search.

```sh
python native_rewrite_transfer.py --mathlib "$MATHLIB" --lean "$LEAN" --out /tmp/zr-head-results
```

### Bounded native rewrite frontier

Lean 4.36.0 and the same pinned Mathlib revision. Compare the unchanged
finisher alone, up to three native greedy `rw?` calls followed by that
finisher, and a FIFO frontier using native checked rewrites with their
separate metavariable contexts. The frontier tries the finisher on the
initial goal and each distinct successor, keeps a maximum depth of three,
expands at most three states, and takes at most three rewrites per expansion.
It deduplicates the complete displayed goal list, including hypotheses;
matching displays are not a proof of definitional equivalence. The arms
share a 100,000-heartbeat cap per theorem, not equal finisher calls or
equal elapsed time.

| Cohort | Direct | Greedy | Frontier | Repeated successors / tried |
| --- | ---: | ---: | ---: | ---: |
| Prior Finset diagnostic | 1/10 | 1/10 | 2/10 | 12/74 |
| New Finset BooleanAlgebra source | 0/4 | 1/4 | 2/4 | 3/25 |

All closures passed Lean and the axiom audit at the original declaration
scope. The frontier retained the baseline successes and added `sup_bot`
and `compl_erase`. It left 44 and 15 queued states unexpanded respectively
(including states remaining when a proof was found), so these results do not
attribute misses uniquely to unavailable rewrites versus scheduling versus
finisher failure. Not a controlled isolation of cycle removal alone, nor
evidence of broad transfer. No model calls, training, or reference tactics
in the search arms.

Run `python frontier_transfer.py --mathlib /path/to/mathlib --lean /path/to/lean
--cohort diagnostic --out /tmp/zr-frontier` from this directory with Mathlib's
`LEAN_PATH` from `lake env printenv LEAN_PATH`, and repeat with `--cohort fresh`.

### Duplicate-state ablation on five fresh Finset modules

Held the native candidate generator, finisher, FIFO order, depth (three),
width (three), expansion cap (three), and 100,000-heartbeat theorem limit
fixed. The only treatment was whether a repeated displayed goal list was
skipped or also given a finisher attempt and eligible for the queue.
The 22 goals come from Basic, Dedup, Image, Insert, and Sym; each source
proof served as a positive control, not as search input.

| Arm | Lean-accepted |
| --- | ---: |
| Direct finisher | 3/22 |
| Native greedy `rw?` chain | 8/22 |
| Frontier, repeats skipped | 7/22 |
| Frontier, repeats retained | 7/22 |

Both frontier variants closed the same goals and detected 21 repeated
successors in 128 candidates across 49 expansions. Skipping repeats left
73 states queued but unexpanded instead of 94, without changing coverage.
Greedy additionally closed `Dedup.lean::toFinset_ssubset` (see exact result ID in
the receipt). This fresh cohort does not reproduce the earlier frontier
advantage. It supports keeping deduplication as queue hygiene, not claiming
a proof-rate improvement or replacing greedy search.

Reproduce with `frontier_transfer.py --cohort ablation` and the same pinned
Mathlib setup used above. The raw receipt is compressed with gzip.

### Source-scoped archive reader pilot

Preselected seven goals from Finset Density, Interval, Piecewise, Sigma,
and Sum. At each declaration, search only propositions imported under
`Finset`; earlier local declarations and the target module's completed
environment are deliberately not indexed. Compare name-word overlap
against elaborated conclusion symbols plus a relation-head feature,
using the same candidate pool and up to six distinct exact declarations
per reader. Both portfolios start with the unchanged finisher, then try
apply and both directions of rewrite with that finisher under one
100,000-heartbeat cap. Separate single-action probes measure progress;
their classifications are not counted as completed proofs.

The initial collector inspected only Lean's `.thmInfo`. This missed
public imported theorems exposed through `.axiomInfo` in module mode
(confirmed for `Finset.mem_union`, `Finset.mem_cons`, and
`Finset.coe_eq_empty`). In the Piecewise scopes, the pool grew from
**3 to 835** after admitting safe proposition-valued public declarations.
Across this cohort it grew from **3–25 to 835–2,027**. This is a metadata
distinction; a closure would still have to pass the separate axiom audit.
The experimental fix does not change the production ranker.

| Pool | Reader | Goals changed by at least one candidate | Closed by portfolio |
| --- | --- | ---: | ---: |
| Theorem metadata only | Lexical | 2/7 | 0/7 |
| Theorem metadata only | Typed | 3/7 | 0/7 |
| Public propositions included | Lexical | 1/7 | 0/7 |
| Public propositions included | Typed | 3/7 | 0/7 |

Direct solved 0/7; the original source proofs passed their checks. In
the broader pool, typed search changed states in 8/126 single attempts
versus 1/126 for lexical, but no state led to a proof. The test is too
small and scope-limited to establish a ranking advantage. It does isolate
a concrete eligibility problem, and it motivates measuring reference
premise coverage separately from the ability to compose applicable steps.
No predictive model was fit: there is no disjoint labeled training corpus
for this comparison yet.

Rerun `archive_transfer.py --mathlib /path/to/mathlib --lean /path/to/lean
--out /tmp/archive-public` with the pinned setup and optionally pass
`--thminfo-only` to reconstruct the original candidate pool.

### Direct proof-dependency audit

On the same seven pinned goals, extract each accepted reference proof's direct
kernel-expression constants at the original source position. Replay each
reference with the existing axiom audit. These are proof-term occurrences,
not a minimal premise set or an annotation of which tactic caused progress.
Do not feed these labels to either archived reader.

| Diagnostic | Goals tried | Goals with a changed state from a supplied reference premise | Goals closed |
| --- | ---: | ---: | ---: |
| Same-scope reference shortlist | 3 | 2 | 0 |
| Wider-scope reference shortlist | 7 | 6 | 0 |
| Replayed original proof | 7 | — | 7 |

Five goal–premise occurrences across three goals met the original archive
scope. Lexical retrieved one and typed retrieved none. Three further
occurrences were public declarations in the current source module, excluded
by the archive's imported-only rule; 83 were eligible theorem/axiom constants
outside its namespace. The oracle arms put up to six matching reference
names first, followed by the previous typed shortlist as filler to six unique
slots. Same-scope excludes goals with no eligible reference name. Wider-scope
prioritizes same-scope then current-module then other public names, each
sorted by name. Both use the unchanged direct/apply/rewrite/residual portfolio
and its 100k heartbeat limit. This wider diagnostic is not an exhaustive
oracle and generic actions (e.g. applying transitivity) count as changed
states, not as useful progress.

The clearest application case is the two Interval goals: both readers missed
`Finset.ext`. Providing it allowed the unchanged `apply` to change the goal
in both cases, yet neither full portfolio closed the proof. Scope and ranking
therefore miss some actual reference premises, and better retrieval alone
did not overcome this solver's application limit. A focused follow-up would
rerank on the residual membership goal after extensionality, with equal
heartbeat limits and the model weights still frozen.

Reproduce using the pinned Mathlib checkout and its cached dependencies:
`python archive_dependencies.py --mathlib /path/to/mathlib4 --lean /path/to/lean --out /tmp/zr-deps`
with `LEAN_PATH` from that checkout's `lake env printenv LEAN_PATH`.
The [summary](data/typed-choices/archive-dependencies-summary.json) and
[full receipts](data/typed-choices/archive-dependencies.json.gz) include the
pinned source digests, shortlists, and oracle outcomes.

### Reranking after Finset extensionality

A fresh source-position cohort from BooleanAlgebra, Option, PImage, Prod,
Filter, and Union used the first six hash-ordered miner candidates per file
(18 available in total). Eleven changed goal state under the fixed
`apply Finset.ext; intro zrElement` prefix; seven rejected the prefix and are
not in the paired comparison. All eleven original controls replayed and
passed the axiom audit. The scope and original typed scorer were held fixed.
The two retrieval arms used six candidate slots each; all four used the
same finisher and 100k Lean heartbeat cap per attempt.

| Arm | Accepted |
| --- | ---: |
| Rank on original goal, no extensionality prefix | 5/11 |
| Extensionality prefix, no shortlist | 6/11 |
| Extensionality prefix, original shortlist | 7/11 |
| Extensionality prefix, residual shortlist | 6/11 |

Reranking changed all eleven lists, rescued no goals, and dropped
`product_singleton` compared with reusing the original shortlist after
extensionality. Without the prefix the solver also closed `compl_erase`,
which the three extensionality arms missed. The branches therefore have
complementary successes, but their union is not an equal-budget portfolio
result. The next test should share one heartbeat limit across a backtracking
portfolio, and test whether applying several shortlisted rewrites together
can help where individual application failed.

Reproduce with the same pinned Mathlib setup as above:
`python residual_retrieval.py --mathlib /path/to/mathlib4 --lean /path/to/lean --out /tmp/zr-residual`.
See the [summary](data/typed-choices/residual-retrieval-summary.json) and
[raw receipts](data/typed-choices/residual-retrieval.json.gz).

### Two routes under one heartbeat cap

On the same eleven goals, a Lean `first` portfolio tried the original goal
and the extensionality branch, accepting each branch only when it closed all
goals. Both branches share a single 100k heartbeat cap and the same six
retrieved names. This equal-cap comparison does not measure wall time or
assert equal actual compute.

| Arm | Accepted |
| --- | ---: |
| Original goal only | 5/11 |
| Extensionality only, original shortlist | 7/11 |
| Original goal, then extensionality | 8/11 |
| Extensionality, then original goal | 8/11 |
| Original goal, extensionality, then joint shortlist simplification | 8/11 |

Both orders recovered exactly the union of the two single-route successes
within the cap. The extra goal over extensionality alone was
`compl_erase`. Adding `simp only` over the six names after extensionality
closed no further goals. This is a same-cohort pilot, not a held-out
improvement estimate. The comparison neither retrains nor changes the
production solver.

Run `python residual_portfolio.py --mathlib /path/to/mathlib4 --lean /path/to/lean --out /tmp/zr-portfolio`.
See the [summary](data/typed-choices/residual-portfolio-summary.json) and
[raw receipts](data/typed-choices/residual-portfolio.json.gz).

### Held-out test of the two-route solver

The root-first portfolio was frozen before running this comparison. The
typed scorer, six-name shortlist, finisher and single 100k heartbeat cap
were unchanged. All accepted proofs and reference controls passed the
existing axiom audit.

The fixed source scan applied the original miner (at most eight hash-ordered
candidates per file) to Max, Sups, Lattice/Fold, Preimage, SymmDiff, and SDiff
at the pinned Mathlib revision. It screened **17 declarations**;
**none** admitted the exact `apply Finset.ext; intro zrElement` prefix.
This is a cohort eligibility failure, not a result of zero proofs in
17 solver attempts. Selection by file and proof shape does not guarantee
a top-level Finset equality.

The separately specified fallback had 12 compositional identities using
union, intersection, difference, and filtering. All 12 admitted the
prefix. The direct, extensionality-only, and combined arms each closed
**12/12**, the same goals. There was no gain on these controls, and the
natural transfer question remains unresolved. A stronger next evaluation
should select eligible equality goals before judging solver outcomes,
then ensure the direct baseline is not already at ceiling. No model
weights or production configuration changed.

Run `python portfolio_holdout.py --mathlib /path/to/mathlib4 --lean /path/to/lean --out /tmp/zr-holdout`.
See the [summary](data/typed-choices/portfolio-holdout-summary.json)
and [raw receipts](data/typed-choices/portfolio-holdout.json.gz).

# Conjecture and certification loop

ZetaReplay's long-term objective is an autonomous mathematical researcher:
a system that proposes statements, seeks counterexamples, finds proofs,
checks novelty, and improves from verified work. The present implementation
is a deterministic baseline in a restricted language, not a learned
researcher.

1. Enumerate typed candidate identities from a small grammar of list
   statistics.
2. Screen them against finite examples and record explicit counterexamples.
3. Give each survivor the same two proof strategies: reflexivity, then
   induction with a fixed simplifier and arithmetic solver. Check the
   resulting declaration with Lean, audit axioms, and recheck the complete
   certificate file separately.
4. Challenge unproved survivors beyond the original screen. Reuse screened
   counterexamples in a second pass as a simple form of search feedback.

```sh
python discovery/run.py --lean lean --out discovery-run
lean discovery-run/Verified.lean
LEAN_BIN=lean python -m unittest discover -s tests -v
```

Use Lean 4.36.0. The run is CPU-only and never updates model weights, executes
model-generated code, or publishes conjectures. The only proof input to the
checker is rendered from the fixed grammar and proof strategies.

The next model experiment should test whether a learned proposer can rank
useful conjectures better than this enumerator under the same proof and
compute budgets. Keep conjecture proposal, proof search and feedback as
separate components so each can be evaluated in isolation. Any successful
proof must be kept separate from novelty checks: screen for statement
equivalence against a pinned library, check relevant prior work, and have
an expert judge mathematical value before making a discovery claim. A
failed lookup is not proof of novelty. Retraining requires frozen,
family-held-out evaluation, provenance and separate promotion of a candidate
checkpoint. Never feed the evaluation goals back into training.

## Cross-family witness transfer

The [cross-family comparison](../experiments/cross-family-discovery) tests the
complement witness bank on reversal and duplication, with exhaustive
length-matched prefix controls. It isolates search ordering from proof success
and checks every recorded counterexample in Lean.

## Learned conjecture ranking

The [ranker pilot](../experiments/learned-conjecture-ranker) compares a small
model trained on past Lean verdicts with fixed rules. It holds the candidate,
probe and query budgets constant, and keeps ranking distinct from live
proof search.

## Probe selection

The [probe-selection pilot](../experiments/probe-selection) tests all six
fixed pairs from the four-word probe pool and an exploratory degree-based
routing rule, with a new Lean-certified woven-path family.

## Recursive weight training

`python -m discovery.recursive --lean lean --out recursive-run` runs two
CPU checkpoint cycles on fixed path transformations. The incumbent ranks
conjectures; Lean certifies proofs or concrete refutations; only certified
discovery outcomes enter replay. The optimizer starts from the incumbent
weights. A challenger replaces the incumbent only if it obtains a strict
gain on the round's reserved transformations with no per-family regression.
A rejected checkpoint remains available for inspection but is not used to
initialize the next round. No confirmation labels enter replay.

The output records a frozen split and optimizer manifest, training data,
parent/child checkpoints, matched confirmation queries, gate decisions
and independently rechecked Lean certificates. Training, checkpoints
and certificates are linked by content hashes. It is a CPU proof of
concept for a small conjecture ranker, not a recursive fine-tune of the
published language model or evidence of mathematical novelty.

## Scaling the recursive ranker

`python -m discovery.scale --lean lean --out scale-run` expands the
candidate grammar and compares a new 11-weight update with a 171-weight
update. Both start with the first promoted checkpoint's scores, consume
the exact same Lean-checked rows, and receive the same evaluation budget.
The wide ranker adds fixed interactions between features, not additional
proof signals. The promotion check is unchanged, with the smaller model
preferred if both pass and tie. This is still the CPU conjecture ranker.

The [area-probe diagnosis](../experiments/area-probe-diagnosis) holds
those checkpoints fixed and varies only the area probes. The original
pair aliases many coefficients, while probes that identify the
coefficients recover the proofs without any new training.

The [quadratic probe experiment](../experiments/quadratic-probes)
extends the area grammar to seven terms. It contrasts an identifying
fixed probe basis with adaptive screening and includes a certified
out-of-grammar control.

The [counterexample-guided revision experiment](../experiments/counterexample-revision)
uses a checked refutation to move from a linear coefficient model to
an induction-certified law for any copy count. A matched two-query
fixed-width repair certifies only its two individual counts.

The [program-cost transfer test](../experiments/program-cost-transfer)
keeps the finite-difference proposer pinned and measures a new domain.
It separately records automatic proofs, synthesis refutations, and
correct candidates that exceed the current proof template.

The [lemma-retrieval test](../experiments/lemma-retrieval) builds a
Lean-core equation index from elaborated declarations. It retrieves
facts from a new conjecture's operation symbols, tests them under a
fixed Lean-check budget, and compares retrieval with unrelated facts.

The [harder weight holdout](../experiments/harder-weight-holdout)
compares an incumbent and an updated checkpoint on 60 new area laws.
Probes, candidate grammar, feature map, and Lean prover are identical
across arms. Success is paired by conjecture family, not inferred from
a change in training loss or weight count.

The [ambiguity-gated probe experiment](../experiments/ambiguity-gated-probes)
rechecks the two frozen weight rankings and only takes a third
observation when their two-word screen leaves distinct formulas
consistent with the same evidence.

The [parity grammar-switch test](../experiments/parity-grammar-switch)
compares switching out of a plain polynomial only after refutation
with starting in a parity-aware grammar. A period-three control
checks that neither policy reports an unsupported law.

The [residue-period selection experiment](../experiments/residue-period-selection)
searches periods 1 to 4 and constructs a universal residue-induction
proof once a candidate survives its checks. The fixture still
requires abstention when no supported period fits.

The [period escalation test](../experiments/period-escalation)
uses Lean-checked third finite differences to rule out a supported
period before widening the search. It separates a failed fit from
an unproved conjecture; only the first can trigger expansion.

The [Erdős proof-search warm-up](../experiments/erdos-proof-warmup)
moves from numerical conjecture fitting to proving fixed Lean
statements. It separates bounded checks from structural lemmas and
excludes independent references from the proof-search context.

### Erdős digit-set composition

`python -m discovery.erdos_compose --lean /path/to/lean --out /tmp/erdos-composition`
compares the fixed tactic slate with an authored, reusable truncation
rule. The reduction chooses the first power of each base strictly above
the target, checks finite absence, and lifts it to every digit depth.
The library-removal control reruns the same tactic without the checked rule.
This is a targeted experiment, not a learned proof planner or a solution
to the density problem.

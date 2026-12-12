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

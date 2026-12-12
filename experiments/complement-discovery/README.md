# Complement identities: discovery baseline

The search generated 17 candidates over binary grid paths. The finite
screen refuted 13. Lean certified three universal statements: exchanging
down and right swaps their counts in both directions, and the original and
exchanged path areas add to the product of the two step counts. These
are familiar combinatorial identities, not mathematical novelty claims.

The false bound `area (swapSteps xs) + area xs ≤ 9` passed all 127 paths
through length six and failed both proof strategies. The next length
supplied a concrete counterexample. This is a control for confusing finite
agreement with a universally true statement.

Replaying the same grammar and proof budget with the prior counterexamples
first reduced short-screen evaluations from 548 to 532 while reproducing
the certificate byte for byte. Proof search still used eight attempts.
This measures how witness ordering helps on repeated cases; it is not
evidence of learned generalization or improved neural weights.

- [Lean certificate](Verified.lean)
- [Lean-checked counterexamples](Refutations.lean)
- [Full candidate and witness log](run.json)
- [Reproduction and promotion criteria](../../discovery)

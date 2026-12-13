# Staged retrieval on residual Lean goals

Run the same `simp_all`, `omega` and `grind` baseline from the
[upstream tactic gate](upstream-tactic-gate.md). On goals it leaves open,
compare three policies with at most three isolated checks per arm:

- Direct: use Lean's library search with no structural transformation.
  Its other slots try general simplification and arithmetic.
- Decomposed: use a core bit-vector-to-Nat simp set, extensionality,
  or the original goal, then run the same library search.
- Retrieved: use those exact three transformations, but before the
  finish, run two rounds of choosing up to two library rewrite
  theorems by matching constants on their left-hand sides against the
  current elaborated goal. Neither a theorem name from the previous
  diagnostic nor a source proof enters the policy.

The data come from exact, hash-pinned ranges in five Lean regression
source files. We report the two legacy misses separately from the new
ranges, and run two false controls. The catalog is the imported Lean
environment; it may contain equivalent library lemmas, which the proof
engine is allowed to use. Source proofs are checked in separate
processes. Each accepted proof passes the pre-existing axiom audit.

This is a narrow, public development experiment. The normalization
choices were inspired by the earlier misses, and the premise count
was chosen on a legacy regression. New ranges are previously unused
by this project, not a sealed or model-contamination-free holdout.

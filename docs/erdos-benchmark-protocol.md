# Erdős proof-search milestone

The capstone is an exact, genuinely open Erdős statement, with
independent mathematical review. This warm-up is deliberately
different: ten locally authored Lean goals tied to finite digit
sets in Erdős Problem 125. It does not ask for a density theorem
or use a weaker claim as a stand-in for solving the original
problem.

- The fixture separates bounded computations, structural
  mathematical lemmas and a false control. Finite success is not
  counted as structural proof-search performance.
- A proof engine sees only the definitions and one statement.
  Reference proofs and earlier task certificates are excluded from
  the proof context. Each proof is a fresh Lean invocation.
- Use a fixed ordered tactic slate, at most eight attempts per
  goal, a 150,000-heartbeat limit per invocation and a 12-second
  subprocess timeout. This is a deterministic automation baseline.
- Check each accepted theorem's dependencies against an axiom
  allowlist and run a deliberate admission canary. Preserve every
  rejection. The reference pass is an independent integrity check,
  never part of the prover prompt.
- For a future full problem, pin the correct upstream statement,
  audit its translation and variant, disclose training and
  retrieval restrictions, and retain proof and compute logs. An
  exact solved public problem is a retest target, not evidence of
  novelty or proof-contamination resistance by itself.

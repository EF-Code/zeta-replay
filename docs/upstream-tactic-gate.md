# Upstream Lean tactic gate

Use independently authored regression examples from the Lean 4.36.0
test suite. Freeze exact source ranges and full-file SHA-256 digests
before scoring. Selected examples are distinct developments, not a
random sample. The task is to compile the exact proposition in an
isolated process, excluding the original proof and earlier examples.
Compile the original proof separately to verify extraction.

The first three slots are identical: simp_all, omega and grind.
Every arm gets at most one additional slot with the same time and
heartbeat limits. Compare a fixed final rfl, each of four fixed
specialists, and a statement-only router that picks one specialist.
Proof terms must pass Lean's axiom audit. Score all examples and
the subset not solved in the shared first three slots. The independent
problems are public regression tests designed around specific tactics;
this is a tactic-dispatch experiment, not a sealed model benchmark.

Upstream proofs establish that the extracted statements and contexts
elaborate. They are not credited as benchmark proofs and can use native
decision procedures. Candidate scores are stricter: keep the existing
axiom allowlist even when a native checker elaborates successfully.

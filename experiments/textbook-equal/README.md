# Equal total budget: native Lean vs audited root replay

Twelve [frozen ProofNet-Verified statements](manifest.json) cover elementary group and ring properties. Statement-only manual selection was done before proof search. Subjects outside this scope and previously tracked IDs are excluded. The checker reads no reference proofs. A failure to elaborate an original statement stays visible, does not count as a failed proof, and is not replaced.

Each arm has at most four Lean search processes: one common native portfolio and three additional slots on a residual. Each slot is capped at 250,000 heartbeats and 50 wall seconds. These imply equal upper bounds of 1,000,000 Lean heartbeats and 200 solver-process seconds per arm per target. Stopping after an accepted proof gives fewer actual slots and is recorded explicitly. Common time is charged to both arms in aggregate summaries. Elaboration and independent verification are symmetric bookkeeping, outside the search budget.

The native arm spends its extra slots on Aesop, exact search, and another simplification/decision portfolio. Replay spends one slot on exploratory diagnostics, one on independently applying the recovered declaration names, and one on an Aesop-first root rewrite fallback. Exploratory proof terms and tactic text are never reused or scored. Every accepted script must pass a separate Lean process and the same standard-axiom allowlist.

With the [pinned setup](../textbook-transfer#reproduce), run:

```sh
python -m discovery.textbook_equal --lean "$LEAN" --proofnet "$PROOFNET" \
  --manifest experiments/textbook-equal/manifest.json --out /tmp/textbook-equal.json
```

Pass the same output file to resume the checkpointed prefix. This is a measured search-policy comparison on a narrow public cohort, not a field-frontier or model claim.

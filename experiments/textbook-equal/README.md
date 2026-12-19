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

## Result

[Full receipt](results.json). All 12 elaborated. Both arms independently proved exactly the **same 4/12 goals**, with no discordant result. Three passed the shared native portfolio. The fourth, ProofNet 224, timed out in the shared portfolio; the native residual arm recovered it with `exact?`, while replay recovered `normal_inf_normal` and produced an independently accepted script. The two arms each used 38 actual slots and had four wall timeouts (including the shared timeout charged to both); no heartbeat cap was recorded. Measured summed slot time was 587.3 seconds for native and 686.2 seconds for replay. Work was not hardware-isolated, so this is a search-cost receipt, not a comparative speed claim.

Of nine residual cases, eight produced at least one eligible root name; the ninth had a scout wall timeout. Only one of the eight became a proof. This result supports neither a default replay change nor a frontier claim.

## Post-hoc failure attribution (not scored)

[Attribution receipts](posthoc-attribution.json) match the archived proof propositions to the frozen current propositions before checking them. For ProofNet 213 (inverse of a list product), supplying the four relevant rewrite names without induction did not finish within the wall cap. Structural induction with ordinary simplification passed independently. The unchanged archived proof also passed twice [on an isolated same-cap retry](posthoc-reference-213-retry.json); the earlier timeout was not a kernel rejection. For ProofNet 234 (normality through subgroup inclusion), the archived proof passed independently. The supplied equality lemma and bare instance synthesis both failed; explicitly rewriting by the inclusion identity and then synthesizing the class passed independently. The old archive also discusses a false variant with a weaker hypothesis; the checker selects only the corrected statement, which matches the frozen one.

[Independent mechanism control](transport-mechanism-control.json): with `h : b = true` and only the global instance `Ready true`, neither exposing `h` nor bare `infer_instance` closes `Ready b`. The exact tactic `rw [h]; infer_instance` closes it and independently verifies with no axioms. This distinguishes transport from name availability, but is not transfer evidence.

Next evaluation design: freeze an outside-source partition of class-typed mathematical targets (e.g. transport of algebraic or topological structure across equality) and a non-class typed negative-control partition. Remove source declaration names and case identities from the accessible environment, reject direct aliases, and do not use these two studied cases in either partition. Compare: native portfolio; same-name exposure with bare synthesis; and at most two kernel-checked targeted rewrites followed by instance synthesis. Give all arms the same total search slots, heartbeat and wall limits; audit all final scripts in a fresh process. Do not tune using that partition. This is a design, not a newly locked cohort or a score.

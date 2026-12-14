# Prospective native-exact and retrieval portfolio test

Question: at the same Lean budget, does running native `exact?` first and
falling back to a narrow indexed search solve more unseen ProofNet goals
than either strategy alone? The motivation is the earlier
[textbook transfer diagnostic](../textbook-width/RESULTS.md), in which
`exact?` found a necessary premise missed by typed-symbol ranking.

The procedure hashes new cases into order, excludes all earlier screened
IDs (including the first width experiment), screens same-exercise and
lexical overlap, and checks statement elaboration without running any proof
arm. It freezes a target of one Artin and two goals each from Dummit,
Herstein, Munkres, and Rudin. Axler is not targeted because the preceding
study exhausted its remaining eligible statements. Any further shortfall
is recorded, never replaced from a different family.

| Arm | Procedure |
|---|---|
| Native exact | `intros; exact?` |
| Ranked | Exact bounded shortlist computation, use its first premise with state search |
| Portfolio | Native exact with a local cap of 50k Lean heartbeats; if it fails, restore the live goal and do the ranked arm |

All arms have the same 250k enclosing Lean heartbeat cap and 50-second
wall cap. Time spent in the failed native phase still counts against the
enclosing budget; Lean's heartbeat checks are cooperative, not a hard
preemption schedule. Arm order rotates by source digest. Score only
kernel-accepted proofs that pass the dependency audit. No training or
language model is used. This compares procedures, not new mathematics.

Use the [pinned ProofNet/Mathlib/Lean setup](../textbook-width/README.md),
then run:

```sh
python -m discovery.textbook_portfolio --lean /abs/lean \
  --proofnet /abs/ProofNet-Verified --index /abs/fresh-index \
  --manifest experiments/textbook-portfolio/frozen.json \
  --out experiments/textbook-portfolio/results.json
```

Results save one completed arm at a time. Reuse the same manifest and
output on resume, with a fresh index directory. The summary rejects
missing arms.

# Feedback-selected practice, frozen proposer

Inspired by [ArtRL](https://arxiv.org/abs/2612.21970), this is an offline
ablation of curriculum scheduling, not a replication of the RL method.
The Lean prover tries six handwritten tactic routes; neither the published
adapter nor a language model runs. Task tiers are authored in advance.
Lean success or failure can change which tier is practiced next, but the
pilot does not synthesize tasks or rewrite verifiers.

For each of three families (natural-number arithmetic, lists, Booleans),
the fixed scheduler practices two rounds at each tier. The adaptive
scheduler starts at the middle tier, goes up on two successes, down on
two failures, and otherwise stays put. Both update identical route
statistics and try the same number of proof scripts: 36 practice attempts
then 24 transfer attempts per arm and seed, with a 20,000 Lean heartbeat
limit per attempt. Six prior permutations test sensitivity to initial
route ordering. They reuse the same 12 generated transfer goals and
are not six independent datasets. Practice outcomes are memoized but
neither scheduler sees the result of an unselected attempt.

Both route rankings are fixed before checking transfer. Proofs must
close in Lean and pass the axiom allowlist audit. An independent
wider-tactic control closes all 12, but it is not budget-matched. The
existing Mathlib and textbook holdouts were not run or modified.

| Arm | Mixed practice rounds (one success, one failure) | First-attempt transfer | Within two attempts |
|---|---:|---:|---:|
| Fixed | 65/108 | 11/12 for each seed | 11/12 for each seed |
| Adaptive | 71/108 | 11/12 for each seed | 11/12 for each seed |

The adaptive arm changed which tasks received practice and modestly
increased mixed feedback, but **did not improve transfer**. Arithmetic
and list goals are already at ceiling; both arms miss the same Boolean
goal. This does not establish that adaptive practice fails on the model
or natural theorem distributions. The next ablation should use harder
development goals with a baseline below ceiling and a scheduler that
uses residual goal structure rather than only binary acceptance, then
test on a separate sealed cohort before training weights.

A separate post-hoc check on the shared miss found that `simp` left
`a = true → b = true → a = true`. Continuing with
`simp <;> (intros; assumption)` closed the original theorem in Lean and
passed the axiom audit (`propext` only). This is an application failure
for an already-selected route, not evidence of added held-out coverage.

```sh
python -m discovery.adaptive_curriculum --lean /path/to/lean --out /tmp/zr-adaptive.json
```

[Receipt](receipt.json.gz)

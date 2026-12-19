# Optional automatic transport tactic

Use this only when you opt in. No existing evaluation, theorem search command, checkpoint, model weight or repository default changes.

## Run it on a Lean file

The module requires **Lean 4.34.0**, Python 3.10+ for the CLI, and Git only for the fixed Mathlib receipt check. It does not require a model, hosted premise selector, external prover, or Mathlib just to compile and smoke-test the tactic.

```sh
python -m discovery.transport_replay --lean "$LEAN" compile --out-dir /tmp/zr-tactic
python -m discovery.transport_replay --lean "$LEAN" smoke
export LEAN_PATH="/tmp/zr-tactic${LEAN_PATH:+:$LEAN_PATH}"
```

In your own Lean file, import `ZrTransportAuto` and use either `zr_auto_transport` after introducing parameters, or `zr_native_then_transport` to try ordinary simplification and grind first. Set a finite Lean heartbeat/time limit around any benchmark. For example:

```lean
import ZrTransportAuto

class Ready (b : Bool) : Prop where
  witness : b = true
instance : Ready true := ⟨rfl⟩

set_option maxHeartbeats 250000 in
theorem exampleTransport (b : Bool) (h : b = true) : Ready b := by
  zr_auto_transport
```

The selector accepts only a class target. It searches a maximum of eight local directions then sixteen indexed imported directions, one rewrite per branch, discharging side conditions only by assumption. It relies on the declarations in the current import set. It abstains on non-class goals or when no instance is found; it does not generate a chain, invent a theorem, or call an external service.

## Verify public benchmark witnesses

Use the pinned Mathlib revision `5ed2965256430c3649e86755f9576b54eca72435`, the statement-only manifest’s modules and Aesop (already a transitive Mathlib dependency), with `LEAN_PATH` from `lake env printenv LEAN_PATH` in that Mathlib checkout. Then:

```sh
python -m discovery.transport_replay --lean "$LEAN" replay \
  --mathlib "$MATHLIB" --out /tmp/zr-fixed-replay.json
```

This validates the immutable checked-in manifest and algorithm digests, reconstructs accepted scripts from the known policies (it never executes tactic text read from the results), checks the stored script hash, and reruns Lean's proof and axiom audit. It verifies successes from the fixed statement-only comparison, including its historical non-class pass; it does not re-score failures, regenerate search timings, or count them as new benchmark wins.

## Optional diagnostics

```sh
python -m discovery.transport_replay --lean "$LEAN" diagnose \
  --mathlib "$MATHLIB" --out /tmp/zr-diagnostics.json
```

The separate diagnostic module traces fixed seen goals; it does not replace the normal selector or change benchmark verdicts. It distinguishes zero usable changes in the bounded prefix, goal-changing rewrites, class-to-proposition rewrites, and instance search returning none. Raw Lean heartbeats are 1,000 units per user-facing heartbeat. The diagnostic preserves a cooperative 10,000-heartbeat reserve between attempts; its fixed 250,000-heartbeat and 50-second hard caps remain authoritative. [Seen diagnostics](../experiments/textbook-transport-timing/seen-diagnostics.json) and [reserve fixture](../experiments/textbook-transport-timing/ZrDiagSmoke.lean) show exact behavior.

For a separate, exploratory exercise, append `--leaf` to try assumption, reflexivity, simplification, or local proof search only after an actual rewrite removes the class head. This route is not part of `zr_auto_transport`, and is off unless explicitly requested. The [axiom-free class-to-proposition control](../experiments/textbook-transport-timing/ZrLeafControl.lean) rejects the class-only route and independently checks the leaf route.

The [known-case leaf receipt](../experiments/textbook-transport-timing/seen-leaf-diagnostics.json) did not rescue any of the three previously missed class goals. The four ordinary leaf attempts on their productive class-to-proposition rewrites all failed. The alternate route independently confirmed an already solved finite interval measure and proved the synthetic control, but adds no accepted benchmark goal. Keep it disabled.

For a stronger independent comparator, the [pinned LeanHammer smoke](../experiments/leanhammer-smoke) justifies evaluating it as a detached candidate generator first: the combined in-process theorem was rejected, but its suggested stock tactic independently replayed. A fair comparison must charge suggestion generation and fresh Lean audit to the same total per-case budget and freeze a new benign statement-only cohort before searching; a standalone compatibility smoke is not a score.

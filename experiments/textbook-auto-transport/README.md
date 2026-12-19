# Automatic equality transport, disjoint tranche

The [preregistered cases](manifest.json) are disjoint by target from the earlier supplied-rewrite run. They include three natural uniformity class statements, two labeled mathematical derivatives, one deliberately false class target for abstention, and one non-class control. No rewrite name is passed to the solver. Selective sampling around transport-friendly source declarations is a mechanism-enriched diagnostic, not an unbiased theorem-proving benchmark.

Each arm gets the same imports, masked exact source instances, and one 250,000-heartbeat/50-second process. Both use the identical native `simp_all`, `grind`, bare synthesis, and local proof-search routes. Only the treatment can then select one equality without an oracle: at most eight local equality/iff directions, followed by at most sixteen ranked directions from Lean’s pinned imported-declaration discrimination tree. Only assumption side conditions are allowed. Class-only gating happens inside the selector. Indirect library facts remain available. No source proof body is loaded. Any accepted proof is replayed in a separate Lean process with the same allowed-axiom check. A selected trace, when present, is a separately captured diagnostic and never a proof.

Use the [pinned setup](../textbook-transport) and the modules listed in this experiment’s manifest:

```sh
python -m discovery.textbook_auto_transport --lean "$LEAN" --mathlib "$MATHLIB" \
  --manifest experiments/textbook-auto-transport/manifest.json --out /tmp/textbook-auto-transport.json
```

# Timing-only route ordering profile

The [fixed plan](manifest.json) reuses the already-scored ten natural statements and two historical guards from the [source-body-blind benchmark](../textbook-auto-statement-only). Exact source instances remain masked. The policies differ only in order: the native-first policy places the unchanged class-gated transport branch last; transport-first places that same branch before otherwise identical native fallbacks. Both retain bounded Aesop and have one 250,000-heartbeat/50-second search slot for each attempt. Neither becomes the default route.

Three frozen seeds deterministically permute case order and which arm runs first. One worker runs each pair serially. End-to-end Lean-process wall seconds include startup and imports; these are not isolated tactic CPU cycles. Accepted witnesses are rechecked after both timed arms and never counted if independent replay disagrees. Prior cases are intentional; timing and outcome stability are measured, not new proof accuracy.

With the [same pinned public setup](../textbook-auto-statement-only), run:

```sh
python -m discovery.profile_transport_order --lean "$LEAN" --mathlib "$MATHLIB" \
  --manifest experiments/textbook-transport-timing/manifest.json --out /tmp/transport-order.json
```

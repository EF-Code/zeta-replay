# Timing-only route ordering profile

The [fixed plan](manifest.json) reuses the already-scored ten natural statements and two historical guards from the [source-body-blind benchmark](../textbook-auto-statement-only). Exact source instances remain masked. The policies differ only in order: the native-first policy places the unchanged class-gated transport branch last; transport-first places that same branch before otherwise identical native fallbacks. Both retain bounded Aesop and have one 250,000-heartbeat/50-second search slot for each attempt. Neither becomes the default route.

Three frozen seeds deterministically permute case order and which arm runs first. One worker runs each pair serially. End-to-end Lean-process wall seconds include startup and imports; these are not isolated tactic CPU cycles. Accepted witnesses are rechecked after both timed arms and never counted if independent replay disagrees. Prior cases are intentional; timing and outcome stability are measured, not new proof accuracy.

With the [same pinned public setup](../textbook-auto-statement-only), run:

```sh
python -m discovery.profile_transport_order --lean "$LEAN" --mathlib "$MATHLIB" \
  --manifest experiments/textbook-transport-timing/manifest.json --out /tmp/transport-order.json
```

## Independent follow-up, locked but unscored

[Disjoint six-target lock](independent-manifest.json) uses the same header-only scanner and frozen public module-availability list after excluding the full source modules for both previous statement-only/wide cohorts. Quotas leave six natural goals across measure theory and filters; no padding. The independent runner is ready and uses the same one-slot/equal-wall arm policies and three fixed order repeats:

```sh
python -m discovery.profile_transport_independent --lean "$LEAN" --mathlib "$MATHLIB" \
  --manifest experiments/textbook-transport-timing/independent-manifest.json \
  --out /tmp/transport-order-independent.json
```

A lock is not evidence that an ordering transfers. The independent run is a follow-up only if the current profile justifies changing route order; keep native-first otherwise.

## Fixed-goal profile result

[Results](results.json): each ordering retained the same four fresh proofs in all three repeats. All 36 pairs, including the guards, had identical outcomes and accepted witnesses rechecked. Fresh native-first versus transport-first summed process wall by seed was 31.193/32.216 s, 41.161/40.003 s, and 33.780/31.424 s. In total transport-first was about 2.35% lower, but direction flipped, most of the difference was on earlier mutual misses, and the shared native success cost roughly twice as much when transport came first (7.751 s vs 3.861 s across repeats). The historical transport-only successes saved only 0.386 s combined. These are seen-case process timings, not an isolated speed measurement or a demonstrated optimization. **Keep native-first**. The independent lock remains unscored.

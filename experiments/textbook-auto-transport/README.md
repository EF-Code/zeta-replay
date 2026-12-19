# Automatic equality transport, disjoint tranche

The [preregistered cases](manifest.json) are disjoint by target from the earlier supplied-rewrite run. They include three natural uniformity class statements, two labeled mathematical derivatives, one deliberately false class target for abstention, and one non-class control. No rewrite name is passed to the solver. Selective sampling around transport-friendly source declarations is a mechanism-enriched diagnostic, not an unbiased theorem-proving benchmark.

Each arm gets the same imports, masked exact source instances, and one 250,000-heartbeat/50-second process. Both use the identical native `simp_all`, `grind`, bare synthesis, and local proof-search routes. Only the treatment can then select one equality without an oracle: at most eight local equality/iff directions, followed by at most sixteen ranked directions from Lean’s pinned imported-declaration discrimination tree. Only assumption side conditions are allowed. Class-only gating happens inside the selector. Indirect library facts remain available. No source proof body is loaded. Any accepted proof is replayed in a separate Lean process with the same allowed-axiom check. A selected trace, when present, is a separately captured diagnostic and never a proof.

Use the [pinned setup](../textbook-transport) and the modules listed in this experiment’s manifest:

```sh
python -m discovery.textbook_auto_transport --lean "$LEAN" --mathlib "$MATHLIB" \
  --manifest experiments/textbook-auto-transport/manifest.json --out /tmp/textbook-auto-transport.json
```

## Result

[Full immutable receipt](results.json). All seven statements elaborated. **Automatic proved 5/7; native proved 0/7** in the same search budget. The three related natural uniformity targets were 3/3 automatic vs 0/3 native, after masking the exact target instances. The two derived class targets were 2/2 vs 0/2. The false-class and non-class controls were 0/2 in both arms. No heartbeat or wall caps triggered, and all accepted proofs independently replayed.

The selected indexed equalities were `Sum.uniformity`, `uniformity_prod_eq_comap_prod` (a valid alternative to the source proof's rewrite), and `Pi.uniformity`. The two derived targets used the local equality in reverse and forward directions respectively. [A separate kernel theorem](empty-negative.lean) certifies the false target; this was not part of the score. Uniformity goals are related and the source slice is intentionally mechanism-enriched. Treat the five wins as evidence that the selector can recover useful prerequisites without a supplied rule, not evidence of broad transfer or a field-frontier prover.

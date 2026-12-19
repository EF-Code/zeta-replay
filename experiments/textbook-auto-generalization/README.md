# Automatic transport beyond uniformity

[Preregistration](manifest.json). The candidate selector and two tactic routes are identical to [the preceding no-oracle experiment](../textbook-auto-transport). Three natural class targets come from three distinct public Mathlib domains (simple graphs, finite measures, subobjects). Each selected source is a named instance whose proof has the fixed shape of one rewrite followed by instance synthesis. Selection preceded proof attempts and exact target instances are masked equally. The graph emptiness target is a false control; one non-class graph equality checks non-regression. These are not a random benchmark sample, and known stock facts can still help both arms.

Extract these three modules’ public caches and run the same driver:

```sh
python -m discovery.textbook_auto_transport --lean "$LEAN" --mathlib "$MATHLIB" \
  --manifest experiments/textbook-auto-generalization/manifest.json \
  --out /tmp/textbook-auto-generalization.json
```

For a witness in `Type` such as `Fintype`, the driver audits a checked noncomputable definition rather than a proposition theorem, with the same axiom allowlist and independent replay. An initial invocation fetched the preceding certificate-format driver before that change landed; its full output is not the scored run. No goal, search tactic, ranking rule or resource cap was changed.

## Result

[Immutable result](results.json). All five goals elaborated and every success was independently reproduced. The automatic arm proved **3/5** versus **2/5** native. Among the three natural class goals the count was **2/3 vs 1/3**. The one differential gain was from graph combinatorics: the selector found `edgeSet_sup` without an oracle and proved the union-edge `Fintype` witness. The finite-measure target did not close in either arm; the categorical statement and non-class graph equality were shared successes. Both abstained from the [independently refuted](empty-negative.lean) false graph target. No caps or replay disagreements. This demonstrates one transferable behavior beyond uniformity in a small enriched tranche, not a claim of general benchmark leadership.

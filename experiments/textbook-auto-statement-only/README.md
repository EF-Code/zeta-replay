# Source-body-blind automatic transport challenge

The [frozen inventory](manifest.json) selects from public Mathlib declaration **headers**, not using the source proof tactic sequence or proof shape. The availability gate is a frozen list of public modules already compiled in the pinned environment, recorded explicitly in the manifest. The selection accepts stated class heads, removes all previously scored target modules and out-of-scope tags, then applies salted deterministic ordering and quotas. The rules found 54 eligible declared instances and kept 10 targets across sets, measures, filters, and compactness. The shortfall to the maximum of 12 was not padded. Original declarations are masked as instances for all arms. Related imported library facts remain available. The two existing guard cases are separate and do not count in the denominator.

Both arms try the same native simplification, grind, bare instance synthesis, local proof search and Aesop paths. Aesop is capped at 64 rule applications, depth 12 and 32 goals. The treatment appends the unchanged bounded automatic transport tactic. Both use one Lean search process with identical 250,000-heartbeat and 50-wall-second caps. Exact proof witnesses are independently replayed and axiom-audited; only accepted verifications count.

With the public modules in the manifest prepared, run:

```sh
python -m discovery.textbook_auto_statement_only --lean "$LEAN" --mathlib "$MATHLIB" \
  --manifest experiments/textbook-auto-statement-only/manifest.json \
  --prior-wide experiments/textbook-auto-wide/manifest.json --out /tmp/statement-only.json
```

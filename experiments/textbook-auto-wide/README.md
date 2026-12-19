# Automatic transport: exploratory score-blind directory scan

The [frozen manifest](manifest.json) came from the executable `discovery.scan_transport_sources` against the pinned public Mathlib source revision. This rule scans fixed benign directories for explicitly named instances with a single rewrite/simplification rule followed by `infer_instance`, excludes previously used modules and tagged out-of-scope families, then sorts by salted declaration-name digest and applies fixed per-directory, class-head and module quotas. It found **18 syntactically eligible** declarations (10 category, 5 measure, 2 combinatorics, 1 topology) and **11 selected**. No cases were added to meet the intended 12-case gate. This is a below-target **exploratory** tranche, not a confirmatory benchmark.

The runner imports each source module directly, disables the exact named target instance in both arms, and obtains the exact type with Lean's `type_of%` syntax. It never loads or uses a reference proof script. The tactics, one-slot cap, independent axiom audit, and comparative baseline match the [automatic selector experiment](../textbook-auto-transport). Indirect stock Mathlib facts can still help both arms. Neither arm uses `exact?` or external premise search. Import/name/type elaboration failures or verifier disagreements stay visible and never become proofs. Two previously checked guards are rerun separately; they add nothing to the fresh-target denominator.

```sh
python -m discovery.scan_transport_sources --mathlib "$MATHLIB" > /tmp/transport-inventory.json
modules=$(python -c 'import json; print(*sorted({r["module"] for r in json.load(open("experiments/textbook-auto-wide/manifest.json"))["selected"]}))')
(cd "$MATHLIB" && lake exe cache get $modules Mathlib.Combinatorics.SimpleGraph.Basic)
export LEAN_PATH="$(cd "$MATHLIB" && lake env printenv LEAN_PATH)"
python -m discovery.textbook_auto_wide --lean "$LEAN" --mathlib "$MATHLIB" \
  --manifest experiments/textbook-auto-wide/manifest.json --out /tmp/textbook-auto-wide.json
```

## Exploratory result

[Full immutable receipt](results.json). All **11/11** registered natural cases elaborated under their source-directed imports and masks, with no exclusions or substitutions. The automatic route proved **7/11** versus **1/11** for the same native portfolio, with **6 paired gains and 0 losses**. The gains spanned the second marginal of a finite measure, four category-theory classes, and finiteness of a matroid contraction. There were no recorded wall/heartbeat caps or independent replay disagreements. The two reused controls behaved identically in both arms: abstention on the false graph target and success on the non-class graph equality. They are outside the fresh denominator.

This is a score-blind, deterministic sample within a mechanism-enriched source slice, below the intended confirmatory cohort size. It establishes regression-testable breadth for a narrow transport mechanism, not an unconditioned theorem-proving success rate or frontier claim. A stronger next test should lock a source partition without a rewrite-proof-shape filter, compare a stronger audited external baseline under equal total resources, and report both positive and mixed-goal fallback costs.

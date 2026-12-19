# Source-body-blind automatic transport challenge

The [frozen inventory](manifest.json) selects from public Mathlib declaration **headers**, not using the source proof tactic sequence or proof shape. The availability gate is a frozen list of public modules already compiled in the pinned environment, recorded explicitly in the manifest. The selection accepts stated class heads, removes all previously scored target modules and out-of-scope tags, then applies salted deterministic ordering and quotas. The rules found 54 eligible declared instances and kept 10 targets across sets, measures, filters, and compactness. The shortfall to the maximum of 12 was not padded. Original declarations are masked as instances for all arms. Related imported library facts remain available. The two existing guard cases are separate and do not count in the denominator.

Both arms try the same native simplification, grind, bare instance synthesis, local proof search and Aesop paths. Aesop is capped at 64 rule applications, depth 12 and 32 goals. The treatment appends the unchanged bounded automatic transport tactic. Both use one Lean search process with identical 250,000-heartbeat and 50-wall-second caps. Exact proof witnesses are independently replayed and axiom-audited; only accepted verifications count.

With the public modules in the manifest prepared, run:

```sh
python -m discovery.textbook_auto_statement_only --lean "$LEAN" --mathlib "$MATHLIB" \
  --manifest experiments/textbook-auto-statement-only/manifest.json \
  --prior-wide experiments/textbook-auto-wide/manifest.json --out /tmp/statement-only.json
```

## Result and reusable replay

[Full receipt](results.json). All ten natural targets elaborated. Automatic transport proved **4/10**, compared with **1/10** for the stronger bounded-Aesop native control, with **three paired gains and zero losses**. The extra proofs were for finite restricted interval measure, finite measure after trimming, and countable generation of an atBot filter. Both arms passed the reused non-class control and abstained on the reused false control. No recorded caps or verifier disagreements. Summed measured search-slot wall time was **19.2798 s** native and **34.5407 s** automatic. These are recorded costs for this bounded run, not a hardware-isolated latency comparison.

[Opt-in instructions](../../lean/TRANSPORT.md) and [standalone fixed replay receipt](fixed-replay.json): all seven previously accepted fresh/guard scripts, from both arms, were reconstructed by source hash and independently rechecked. This rerun verifies the acceptance evidence; it adds no solves to the score. This small body-blind study controls one important enrichment bias, but remains conditioned on named class heads in a cached Mathlib slice and does not establish frontier performance.

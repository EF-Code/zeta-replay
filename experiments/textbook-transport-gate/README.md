# Can a local rewrite probe save transport work?

Freeze a new module-disjoint cohort from declaration headers at the same
Mathlib pin. Do not replace unelaborated selections. Compare native Lean plus
bounded Aesop, the same native arm followed by automatic transport, and the
same native arm followed by transport only if one of the first four local
rewrite directions changes the target and leaves its class head intact.
The gate neither looks at namespace labels nor searches the global rewrite
index. It does not try instance synthesis during the probe. Probe costs count
in the same 250,000-heartbeat and 50-second cap as the original arms. Report
abstentions, dispatches, extra or skipped proofs, and aggregate attempt time.
Leave the default unchanged.

## Fresh result

All 11 frozen goals elaborated (six from category-theoretic limits, five
across four other families). Both guard rows are excluded.

| Arm | Lean-accepted and replayed | Summed first-attempt wall time |
| --- | ---: | ---: |
| Native + bounded Aesop | 1/11 | 16.491 s |
| Ungated transport fallback | 3/11 | 32.625 s |
| Local-only gated fallback | 1/11 | 17.914 s |

The gate abstained on all 10 native misses. It skipped both extra successful
proofs: `CategoryTheory.Limits.pushout_inl_iso_of_right_iso` and
`CategoryTheory.Limits.isIso_snd_of_mono`. The two successes are real
examples from the same family, not evidence of a broad win. The measured time
saved by gating comes from doing none of the useful fallback work. These are
summed attempt costs from one run, not stable latency estimates.

Do not enable this gate. The next useful candidate would consider evidence
from the indexed rewrite list and charge for collecting it, rather than use
the presence of a usable local rewrite as a prerequisite.

### Reproduce

Use Lean 4.34.0, the pinned Mathlib tree in the manifest, its compiled modules,
and `LEAN_PATH` from `lake env`. From this repository:

```sh
python -m discovery.textbook_statement_replication run --transport-gate \
  --mathlib "$MATHLIB" --lean "$LEAN" --out /tmp/transport-gate.json
python -m discovery.audit_statement_replication --gate lean/ZrTransportGate.lean \
  --mathlib "$MATHLIB" --lean "$LEAN" --receipt /tmp/transport-gate.json --out /tmp/gate-audit.json
python -m discovery.textbook_gate_seen --mathlib "$MATHLIB" --lean "$LEAN" --out /tmp/gate-seen.json
```

The post-run dependency audit confirmed all accepted proofs do not depend
on their masked instance, including both extra successes. The automatic
selector logged imported rewrites for those two successes:
`← CategoryTheory.Limits.inr_comp_pushoutSymmetry_inv` and
`← CategoryTheory.Limits.fst_eq_snd_of_mono_eq`.

The four previously known transport-only wins were replayed separately:
ungated retained all four, and the local-only gate skipped all four. These
seen diagnostics are not included in the 11-goal holdout or its timing.

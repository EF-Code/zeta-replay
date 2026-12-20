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

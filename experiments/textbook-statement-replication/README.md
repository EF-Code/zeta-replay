# Statement-only transport replication

Freeze up to 30 named instances across the same six Mathlib families, excluding
previous target modules and explicitly excluded topics. The pinned source tree,
rather than a previously compiled subset, supplies the module inventory. The
selection reads declaration headers, never ranks by proof body or tactic success.
Stop selection before compiling any new goals. Do not replace an unelaborated
target. Report intended, elaborated, accepted, paired gains/losses, and wall
time separately; the two reused controls are not in the scored cohort.

Run the original 4/10 versus 1/10 benchmark runner unchanged: native tactics
including bounded Aesop versus the same tactics plus automatic class transport.
Both get 250,000 heartbeats and 50 seconds per goal and use independent Lean
replay plus axiom audit. Keep the solver default unchanged.

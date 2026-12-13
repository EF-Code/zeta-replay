# Larger, pre-screened residual Lean benchmark

Freeze a deterministic pool of 137 exact source ranges from five
categories of Lean regression files at revision
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The source selection uses
a per-file cap and a fixed hash order. It excludes the statement
starts and whitespace-normalized statements from the two preceding
upstream suites. This reduces duplication without asserting that
near-equivalent statements have all been removed.

First check that each original reference proof elaborates in the
isolated context. Report failed extractions separately, with the
reason, and do not call them prover failures. No original proof
enters the candidate's process. The three shared tactics form the
initial gate; write the entire screening log and the residual IDs to
disk before trying any candidate policy. This prevents conditioning
on what the staged retriever can prove. Isolation, time caps and the
axiom audit are the same as in the small pilot.

Run the unchanged direct, decomposed and retrieved policies on every
residual, with at most three checks per arm. Report both marginal
and paired results, with category counts to show concentration.
No weight updates and no changes to proof search. This is a broader
source-pinned development benchmark, not a sealed model evaluation.

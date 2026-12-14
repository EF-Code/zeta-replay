# Frozen textbook shortlist transfer

This run tests whether increasing retrieval width helps ZetaReplay's bounded
symbolic proof search on previously untested ProofNet-Verified statements.
Neither the Qwen base model nor the adapter is loaded or trained. The textbook
ranker and search differ from the core-Lean bridge, so this measures the width
hypothesis on the existing textbook system, not direct portability of the bridge.

## Protocol

Select up to 15 goals across six textbook families using a fixed hash order.
Exclude all IDs screened in prior textbook runs, and screen for lexical and
same-exercise overlap (not mathematical equivalence). Check statement
elaboration separately; do not put the resulting axiom in any proof run.
Save goal IDs and source digests before running proofs. Keep shortfalls
rather than filling from another family.

Compare 0, 1, 3, and 6 hints. All positive widths compute the same ordered
top-six list; all arms use the same search and 250,000 Lean heartbeats,
50 seconds of wall time per goal, and deterministic rotation of arm order.
A success requires Lean acceptance and an axiom dependency audit. Neither
the answer proof nor an oracle lemma is supplied. “No hint” means no
*explicitly supplied* lemma; native tactics can still consult their own indexes.

Report paired gains and losses as well as totals. Count heartbeat and wall
timeouts separately. A proof that works at larger widths and uses a supplied
lemma is evidence about retrieval coverage in this pipeline, not about
whether the adapter learned to apply lemmas. A failed run with no oracle
does not identify the bottleneck on its own.

## Reproduction

Use ProofNet-Verified revision `57c4e00534b242138713909050dcaf2162e34c4b`,
Mathlib `5ed2965256430c3649e86755f9576b54eca72435` and Lean 4.34.0. Use
`discovery.textbook_transfer.MODULES` to fetch only the needed Mathlib
cache. From the ZetaReplay checkout, export `LEAN_PATH` via
`lake env printenv LEAN_PATH` from the ProofNet checkout, then run:

```sh
python -m discovery.textbook_width \
  --lean /absolute/path/to/lean --proofnet /absolute/path/to/ProofNet-Verified \
  --index /absolute/path/to/empty-postings --workers 3 \
  --manifest experiments/textbook-width/frozen.json \
  --out experiments/textbook-width/results.json
```

The index directory must be fresh. An existing manifest is validated and
reused rather than sampled again.

The results file checkpoints each arm atomically and can be re-used with a
fresh index directory after interruption. Resume validates the frozen cohort,
the engine and harness source, Lean version, and execution budgets. Run on
comparable hardware if resuming a suite that hit wall-time limits.

# Directed-first application under one budget

The baseline gives directed application 250,000 Lean heartbeats and 50
seconds. The fallback first gives it 125,000 heartbeats and at most 25
seconds. Only after an unsuccessful attempt does it run forward application
with the other 125,000 heartbeats and at most 25 seconds. The runner also
caps the remaining wall time at the shared deadline. No model inference or
training is involved.

| Cohort | Full-budget directed | Split-budget fallback |
|---|---:|---:|
| 13 development residuals | 1/13 | 3/13 |
| Six previously scored disjoint goals | 2/6 | 2/6 |
| Six newly held-out statements | 2/6 | 3/6 |

The retrospective tests kept all three directed successes. On the newly
held-out set, all six statements and named hints elaborated. Ordinary
application solved none. Directed application solved ProofNet 152 and 264
at both budgets. Forward fallback additionally solved ProofNet 312: a
regular-space separation result whose goal expresses disjoint closures
as an empty intersection. The accepted certificate is included. No
directed success was lost in this small sample. This is a positive paired
result on one new problem, not an estimate of general improvement or an
argument for changing the default.

The fresh subset was selected from a separate hash-stratified ProofNet pool.
The six named hints were frozen before running; the subset does not overlap
the original 36 or the earlier six-case holdout. The hints are manually
supplied, so this is an application test, not a retrieval or model benchmark.
The next measurement should use a larger independent cohort and
include compile time and search-budget sensitivity.

From the repository root, using the pinned dependencies and `LEAN_PATH`
from the original textbook transfer diagnostic:

```sh
python -m discovery.textbook_fallback --proofnet "$PROOFNET" --lean "$LEAN" \
  --out /tmp/zeta-fallback-results.json
python -m discovery.textbook_fallback --proofnet "$PROOFNET" --lean "$LEAN" \
  --out /tmp/zeta-fallback-fresh.json --fresh
```

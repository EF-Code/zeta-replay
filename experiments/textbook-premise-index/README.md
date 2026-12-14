# Indexed premise retrieval on the frozen textbook cohort

This is a compute ablation, not a new transfer evaluation. The 24 goals are
the existing frozen ProofNet-Verified cohort, with four goals from each of six
textbook families. No weights were trained or updated.

The baseline visits every eligible imported theorem and extracts type features
at query time. The new arm builds a reverse index from each informative
conclusion symbol to theorem names containing it. At query time it unions the
postings for the current goal, deduplicates the names, and looks up their types
in the live Lean environment. Both arms use the same score, lexical tie
break, top-one premise, and bounded proof-state search. A theorem outside the
union necessarily had zero conclusion overlap and was discarded by the scan.
No proof bodies, benchmark theorem names, or manual hints enter the index.

In each pair, rank-only probes measure complete ordered top-five agreement and
retrieval cost without a heartbeat cap. The separate solver attempts each get
250,000 heartbeats and 50 seconds, including retrieval; the offline build is
reported separately. Only proofs accepted by Lean and passing the existing
axiom allowlist count. State-search tactics and their expansion limits do not
change between arms.

## Reproduce

Use Lean 4.34.0 and the [ProofNet setup](../textbook-state-search/README.md).
The runner checks the Mathlib revision and expects the full import set used by
this cohort. From the ZetaReplay checkout:

```sh
export LEAN_PATH="$(cd "$PROOFNET" && lake env printenv LEAN_PATH)"
python -m discovery.textbook_premise_index \
  --lean "$(command -v lean)" --proofnet "$PROOFNET" \
  --index /tmp/zr-premise-index --out experiments/textbook-premise-index/results.json
```

The recorded run used six worker processes and a shell wrapper calling
`exec lean -j1 "$@"`, so each Lean invocation used one worker thread. Its
rank-only probes had a separate 180-second wall-clock limit. Use
`--checkpoints <new-dir>` to preserve completed pairs if a later case fails.

Use a new empty output directory for each rebuild. The index is a disposable
local benchmark artifact. Rebuild it after changes to the Lean toolchain,
Mathlib revision, imports, or feature extraction. The stamp checks the
Lean version and module-name fingerprint; it is not a content-integrity check
on the dependency checkout or on shard files. The runner pins the dependency
revisions separately. To replay an indexed certificate, set
`ZETA_PREMISE_INDEX` to the rebuilt index path before invoking Lean.

## Results

| Outcome on the frozen 24 | Scan | Index |
|---|---:|---:|
| Lean accepted, with axiom audit | 4 | 4 |
| Search rejected after a completed attempt | 12 | 18 |
| Heartbeat limit | 7 | 2 |
| 50-second wall-clock timeout | 1 | 0 |
| Median retrieval heartbeats | 125,666 | 31,166 |
| Median retrieval wall time in this run | 13.41 s | 3.58 s |

The ordered top five agreed on all 24 goals. Indexed retrieval consumed fewer
heartbeats on all 24; the median within-goal reduction was 66.5%. The median
end-to-end process time fell from 19.76 s to 9.56 s on this concurrent run,
which is not a single-query latency guarantee. The offline build took 21.05 s
and wrote 47.7 MB of logical file data in 41,081 files including the stamp.
The index is a benchmark prototype; that many shards is not a deployment
recommendation.

Both arms proved the same four goals: 3, 199, 215 and 225. Only 3 and 225
used the retrieved premise on the winning path. Six goals that hit the
scan's heartbeat limit reached explicit search exhaustion with the index.
Of these six, three produced no changed state from the retrieved hint
and three produced a residual state but did not close it. Over all 20
non-solves in the indexed arm, nine lacked a changed state from the hint,
nine produced a residual state, and two hit the cap. These traces classify
the observed attempts, not whether a particular theorem could in principle
prove a goal.

The index does not solve ranking or application. The supplied usable
lemma for ProofNet-16 is `Submodule.coe_iInf`; the unchanged ranker places
`Submodule.carrier_eq_coe` first. On ProofNet-23, the correct lemma ranks
first, but retrieval alone still exceeds the configured budget in the
rank-only probe (429,057 indexed heartbeats). Those are distinct failure
modes. On a fresh frozen cohort, the next comparison should test top-one
against a small shared-budget shortlist, with candidate priority based on
whether an application yields a useful Lean state. Both the shortlist and
proof search should be charged to the same budget. No new training is
justified by the present speed result alone.

Validation: 92 Python tests (19 optional skips), plus the core Lean smoke,
forward application and state-search fixtures.

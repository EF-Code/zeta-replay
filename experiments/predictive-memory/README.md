# Predictive retention with bounded proof memory

This pilot combines the fixed resident-memory idea from [Semantic Gravity
Fields](https://arxiv.org/abs/2612.17084) with a small [joint-embedding
prediction](https://arxiv.org/abs/2511.08544) objective. It is not an
implementation of SGF's transformer KV machinery, and it does not use an LLM.
A fixed Lean tactic, `grind`, is the downstream prover. Only two small
embedding tables are fitted, on generated cue/target-lane pairs before test.

Each generated stream includes necessary three-edge evidence and distracting
facts. The final task is formulated as implication, integer equality, or
integer order. The policy streams records into eight fixed-width logical
slots, and at most five exact records are shown to Lean. The full-history
positive control does not share the cap. The experiment tests evidence
addressability, not device memory or disk bandwidth. Slot metadata contains
endpoints, lane, and stream position; the Python receipts are instrumentation
and are not part of the logical memory budget.

The learned writer sees an opaque prefix cue and the lane of the arriving
record, but **not** the final query. Random cue labels are mapped to future
target-lane embeddings by a jointly fitted contrastive objective; shuffled
targets provide a negative control. Similarity and the deterministic
structural writer get the final endpoint IDs at write time. This deliberate
lookahead makes them stronger diagnostics, not deployable no-lookahead
comparators. The structural method is tailored to the three-edge benchmark.
At read time all bounded writers use the same endpoint or three-edge reader.
Neither reader gets the latent lane or the correct proof. The blend reserves
two slots for recency.

- **Stable cue:** the queried evidence is in the expected lane.
- **Changed goal:** the query follows a different lane than the prefix cue.
- **Split evidence:** the critical middle record is tagged with another lane.

## Results

Lean-accepted closures with the structural reader:

| Stream regime | Recency | Similarity | Predictive | Shuffled target | Blend | Structural lookahead | Full history |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Stable cue | 0/24 | 0/24 | 24/24 | 2/24 | 24/24 | 24/24 | 24/24 |
| Changed goal | 0/24 | 0/24 | 5/24 | 9/24 | 1/24 | 24/24 | 24/24 |
| Split evidence | 0/24 | 0/24 | 0/24 | 0/24 | 0/24 | 24/24 | 24/24 |

With the endpoint-only reader, **every bounded writer scored 0/24 in
each regime**. On stable-cue trials the learned writer retained all three
needed records in 24/24 cases, but lexical recall still dropped the
endpoint-free middle edge. Under the other two regimes the learned writer
itself frequently evicted necessary evidence: the structural reader could
not restore it. The shuffled writer occasionally retained a suitable
subset by chance and outscored the cue predictor when the goal changed.
No bounded arm gets credit merely for changing the goal or matching text.

This is a synthetic mechanism check, not evidence of learned semantic
retention on Mathlib or an end-to-end SGF speedup. The corpus has an explicit
cue-to-lane mapping. These results support trying **predictive ranking as a
hint while preserving exact, query-time recovery**, not replacing retrieval
with a predictor. A natural next test should use archived Mathlib premises
and a scope/dependency index without assuming three-edge chains.

## Reproduce

Requires Lean 4.36.0, Python 3.10+, and NumPy (tested with 2.3.5).
Every trial has the same 50,000 Lean heartbeat cap. Accepted declarations
are axiom-audited. The test also requires all full-history controls to
close and checks every closure against exact retained-edge coverage.

```sh
cd experiments/predictive-memory
python -m unittest -v
python benchmark.py --reader endpoints --out /tmp/endpoint.json
python benchmark.py --reader structure --out /tmp/structure.json
python benchmark.py --reader structure --replicate --out /tmp/replicate.json
```

The disjoint-seed replicate with the structural reader confirmed the
pattern: predictive 24/24 (stable), 6/24 (changed), and 4/24 (split);
structural lookahead 24/24 in each. Recency and similarity remained
0/24 in all three. Across both seed sets the predictive writer scored
48/48 stable, 11/48 changed, and 4/48 split.

## Follow-up: recover exact evidence from a bounded archive

On a third, disjoint seed set, all policies used the same cold endpoint
index and exact bridge lookup. Each shortlisted at most two endpoint
candidates per side, checked at most four pairs, and read at most three
exact hypotheses. The index is allowed to grow with history; neither its
storage cost nor its lookup latency is included in the resident budget.
These are limits on returned metadata and lookups, not on the index's
internal ranking work.

| Stream regime | Recency first | Predictive first | Predictive with lane diversity |
| --- | ---: | ---: | ---: |
| Stable cue | 0/24 | 24/24 | 24/24 |
| Changed goal | 0/24 | 5/24 | 6/24 |
| Split evidence | 0/24 | 24/24 | 24/24 |

At **four candidates per side** (at most 16 pair checks, still at most three
exact reads), all three policies closed **72/72**. The six-candidate check
also closed 72/72 for each. This isolates the realistic hypothesis:
prediction may reduce how much metadata must be searched under a tight
budget and stable cues, but a wider deterministic lookup is more robust to
goal changes. The setup exploits exact graph keys and generated three-edge
proofs, so the next validation target is ordinary theorem-library retrieval.

```sh
python archive_followup.py --top 2 --out /tmp/archive-tight.json
python archive_followup.py --top 4 --out /tmp/archive-wide.json
python archive_followup.py --top 6 --out /tmp/archive-wider.json
```

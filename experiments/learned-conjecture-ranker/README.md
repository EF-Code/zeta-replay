# Learned conjecture ranker: matched-budget pilot

A small logistic ranker trained on the **17 Lean-adjudicated complement
candidates** (3 proved, 14 refuted). It saw no labels from reversal, step
duplication, or the newly added framed-path family. The first two are
previously studied testbeds, not blind confirmation data. For the third,
the transformation adds a down and right at the start and a down at
the end. Lean certified three identities and twelve counterexamples.

At each probe budget, all methods saw the same candidate list and
computed exactly the same word-by-candidate comparisons. All use the
number of observed contradictions as the primary ordering criterion.
The probe-only rule breaks ties by a hash of the statement. The second
rule uses expression-degree gap and right-hand-side expression size.
The learned tie-break uses probe outcomes and the same structural
features via a regularized logistic model. Fit settings were identical
across panels. Remaining ties use the same statement hash in all arms.

| Probes per candidate | Candidate queries per family | Probe-only | Degree rule | Learned |
|---:|---:|---:|---:|---:|
| 2 | 1 | 2/9 | 3/9 | 3/9 |
| 2 | 2 | 2/9 | 5/9 | 6/9 |
| 2 | 3 | 5/9 | 8/9 | 6/9 |
| 2 | 5 | 9/9 | 8/9 | 9/9 |
| 4 | 3 | 9/9 | 9/9 | 9/9 |

The table counts distinct Lean-verified positive statements retrieved out
of nine across three families. A candidate query means selecting one
entry from a fixed grammar and consulting its independently checked
label. This isolates ranking; it is **not** a live proof-search,
runtime, or conjecture-novelty comparison.

With two probes the learned ranker had an advantage at budget two,
but lost to the simple degree rule at budget three. On the fresh
framed-path family, the degree rule retrieved all three positives at
budget three, versus two for the learned ranker. At four probes,
including mixed paths DR and RD, all three methods reached the ceiling
by budget three. The measured panel does not justify promoting the
learned policy. The direct next comparison is spending a small fixed
budget on more discriminating probes versus learning to rank ties.
Larger and independently held-out domains are required before either
strategy can support a general transfer claim.

```sh
python -m discovery.rank --lean lean --out conjecture-rank-run
lean conjecture-rank-run/FrameCertificates.lean
```

Use Lean 4.36.0. See [exact rankings, source digests, and fit parameters](run.json)
and the [new Lean proofs and refutations](FrameCertificates.lean).
The released language model was not used or modified.

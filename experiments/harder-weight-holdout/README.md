# Weight-only comparison on 60 new area laws

This pilot keeps both ranking features and probe policy fixed, to
separate learning from the earlier gains that came from changing
probes. It compares the promoted ranker's scores against one new
weight update. The earlier 11 weights are padded with zeros in the
same 171-coordinate feature space that the challenger uses.

The deterministic split includes 24 discovery transformations and
60 confirmation transformations from disjoint prefix/suffix length
groups. Within the affine grammar, signatures on the empty path,
R, and D identify a whole area law. The sampler excludes repeated
signatures within or across splits, including signatures used in
the preceding recursive, scaling and probe-diagnosis experiments.
Split signatures are not ranking or training inputs.

Both arms rank the same 1,274 candidate formulas with the same two
probes (D and RRR), feature map, tie rule, and prover. Each arm may
send one candidate per confirmation transformation to Lean. The
challenger fits 72 Lean-checked discovery rows: 24 proofs and 48
refutations. Its update changed 137 weights. No confirmation
verdict was used to fit it.

| Prefix + suffix length | Incumbent | Updated |
|---|---:|---:|
| 2 + 6 | 15/15 | 12/15 |
| 6 + 2 | 6/15 | 9/15 |
| 5 + 5 | 7/15 | 11/15 |
| 4 + 6 | 9/15 | 13/15 |
| **Total** | **37/60** | **45/60** |

The update gained **8 proofs**, or **13.3 percentage points**:
33 cases passed for both arms, 12 for the update only, 4 for the
incumbent only, and 11 for neither. **Not promoted**: the
predeclared gate requires an overall gain without regression in
any held-out length group. The 2 + 6 group regressed. This is an
in-domain result, not a prediction of gains on different
mathematical domains or on the published Qwen adapter.

## Why the gain came with regressions

On all 16 cases where the proof outcome switched, the update moved
the coefficients (right, down, constant) in the same direction:
`(+1, +3, -3)`. This changes neither test observation:
D constrains down plus constant, and RRR constrains three times
right plus constant. The new weights therefore changed the
preference between formulas that were still indistinguishable
under the fixed probe budget. That preference helped more often
than it hurt, but it was not safe to apply to every length group.

This direction analysis is post hoc; it did not alter the ranking
or gate. A next comparison could dispatch an additional probe only
when compatible formulas still disagree, with the policy frozen
before exposure to fresh groups.

```sh
python -m discovery.weight_holdout --lean lean --out harder-run
lean harder-run/Certificates.lean
```

Use Lean 4.36.0. The [manifest](manifest.json), [run log](run.json),
[training rows](training.json), [incumbent](incumbent.json),
[candidate](candidate.json), and [Lean certificates](Certificates.lean)
record the run and content hashes. Certificate caching shares only
identical queries after ranking; the budget is logical proof
selections, not wall time.

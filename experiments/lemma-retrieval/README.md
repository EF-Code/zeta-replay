# Retrieving the missing Lean lemma

The frozen [program-cost reviser](../program-cost-transfer) inferred
the right rectangle-work formula but failed to prove it with a
uniform induction template. This experiment keeps that template,
extracts operation symbols from each Lean-elaborated definition,
and adds retrieved equations from a pinned Lean 4.36.0 environment.

The index contains **4,721** equation theorems from the List, Nat and
Array namespaces, after a qualified-name filter. It can include
compiler-generated equations. Ranking uses left-hand-side symbol
overlap, head matches, operation rarity and carrier compatibility.
No reference proof or known answer lemma is supplied. The coefficient
proposer fits three numerical observations and checks a fourth; it sees no proof text.

| Case | No retrieval | Retrieved equations | Unrelated equations |
|---|---:|---:|---:|
| Rectangle-work recovery | Not proved | Proved | Not proved |
| Reverse of a repeated list | Not proved | Proved | Not proved |
| Append of two repeated lists | Not proved | Proved | Not proved |
| Map and sum of a repeated list | Not proved | Proved | Not proved |
| Delayed-charge false control | Not proved | Not proved | Not proved |

Rectangle-work was the known development failure. The three list
variations are new to this test, but this is a small suite within a
single library area, not a general Lean benchmark. The two
augmentation arms each try prefixes of size 1, 3, and 8, stopping at
the first success. The unrelated control uses a fixed hash order
after excluding the eight highest-ranked names. It is not a random
sample or an estimate of a chance success rate.

The first retrieved equation for rectangle-work was
`List.sum_replicate_nat`, and adding it alone closed the proof.
A separate greedy removal diagnostic checked that map-and-sum
needed only the retrieved `List.map_replicate` and
`List.sum_replicate_nat` **in addition to the baseline tactics**.
All accepted claims passed Lean and the axiom audit. The false
delayed-charge candidate was independently refuted at input 8.

```sh
python -m discovery.lemma_retrieval --lean lean --out lemma-retrieval-run
lean lemma-retrieval-run/Certificates.lean
```

The [run log](run.json) records the index digest, symbols, actual
retrieved names, search attempts, and removal diagnostics. See the
[Lean certificates](Certificates.lean) for the successful proofs
and the negative control. No weights were changed.

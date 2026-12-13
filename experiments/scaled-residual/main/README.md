# Primary source-pinned pool

The sampling plan selected 137 source ranges. Ninety original reference
proofs elaborated in isolation, and 47 extractions were excluded. Lean's
shared baseline passed 86 of the 90 eligible goals; this left four
for the policy comparison.

| Source category | Selected | Eligible | Baseline passes | Residual |
|---|---:|---:|---:|---:|
| Arithmetic | 31 | 24 | 23 | 1 |
| Bit-vectors | 27 | 21 | 21 | 0 |
| Collections | 34 | 28 | 26 | 2 |
| Functions | 19 | 8 | 8 | 0 |
| Logic | 26 | 9 | 8 | 1 |

All three policies passed all four misses. The retrieved policy did not
add a success over direct library search or decomposition. This rules
out interpreting the earlier three bit-vector successes as a general
advantage on these tasks. The pool is larger, but the residual is
still small and the 47 source-context exclusions limit coverage.

[Summary](summary.json) · [Frozen residual list and screening hashes](residual.json).
The family-specific files retain exclusions, accepted and rejected
attempts, and proof source checked under the existing axiom allowlist.

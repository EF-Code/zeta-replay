# ZetaReplay: live lemma retrieval with a bounded Lean bridge

Twenty-four new goals were authored across four core domains. All references passed Lean 4.36.0 before scoring. The retriever ranked 10,275 core-library theorems from the elaborated statement, without access to reference proof text or labels.

| Input | Lean-accepted proofs | New vs. no hint | Lost vs. no hint | Timeouts / budget failures |
|---|---:|---:|---:|---:|
| No hint | 12/24 | 0 | 0 | 0 |
| Rank 1 | 14/24 | 2 | 0 | 0 |
| Rank 4 | 12/24 | 0 | 0 | 0 |
| Ranks 1–3 | 15/24 | 3 | 0 | 0 |
| Ranks 4–6 | 15/24 | 3 | 0 | 0 |
| Designated reference (one) | 20/24 | 8 | 0 | 0 |
| Ranks 1–6 (post hoc) | 17/24 | 5 | 0 | 0 |
| Ranks 7–12 (post hoc) | 13/24 | 1 | 0 | 0 |

## Paired differences

- Rank 1: `fin-zero-from-sum`, `mapped-equality-injective`.
- Ranks 1–3: `divisor-of-remainder`, `fin-zero-from-sum`, `mapped-equality-injective`.
- Ranks 4–6: `bind-present`, `fin-zero-from-sum`, `map-composition-reversed`.
- Ranks 1–6 (post hoc): `bind-present`, `divisor-of-remainder`, `fin-zero-from-sum`, `map-composition-reversed`, `mapped-equality-injective`.
- Ranks 7–12 (post hoc): `takes-short`.
- Designated reference (one): `bind-present`, `bounded-remainder-difference`, `divide-positive-smaller`, `divisor-of-remainder`, `fin-mod-under-bound`, `fin-zero-from-sum`, `map-composition-reversed`, `takes-short`.

The designated reference was in ranks 1, 1–3, and 1–6 for 6, 11, 12 of the 24 goals, respectively. A retrieved alternative can still win. For example, `Option.map_injective` ranked first on `mapped-equality-injective` and closed it, while the named reference lemma ranked 562nd.

## Interpretation

The main comparison shows that actual retrieval can add checked proofs. Ranks 1–3 and ranks 4–6 tie in total proofs but solve different goals; this pilot does not establish rank quality at three candidates. The width comparison is post hoc on this same suite, so freeze the width and compare on another cohort before adopting any ranking change.

The reference control uses one named ingredient from a verified proof, not the whole proof. Its result is not an upper bound on everything that can be proven. All arms check kernel acceptance without placeholder axioms.

No model weights were loaded or changed. The repository suite ran 89 tests: 70 passed and 19 skipped.

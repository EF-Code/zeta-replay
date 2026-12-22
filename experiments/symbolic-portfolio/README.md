# Symbolic proof portfolio pilot

Completed on GitHub Actions [run 51141391475](https://github.com/EF-Code/zeta-replay/actions/runs/51141391475) using pinned Lean 4.34.0, Mathlib and ProofNet-Verified. The frozen 24-case cohort contained 21 elaborated targets; 3 failed screening (Axler 25 and 207, Dummit 229). All four arms used the same statement prelude, 64 outer-action cap and 30 s search / 30 s independent replay timeouts. Retrieval index: 244,983 declarations, 4.56 s to rank.

| Arm | Lean-accepted / elaborated | Total wall seconds | Outer actions |
|---|---:|---:|---:|
| Generic | 2/21 | 117.66 | 225 |
| Local symbolic | 2/21 | 129.62 | 305 |
| Premise-aware symbolic | 3/21 | 120.01 | 507 |
| Typed hybrid | 3/21 | 135.01 | 799 |

The premise-aware and typed hybrid arms both added proofnet-81 (cyclic product groups), using Group.isCyclic_prod_iff. All accepted proofs were independently replayed with only standard permitted axioms. The two baseline wins were proofnet-190 and proofnet-191. The observed increase is one problem in this cohort, not a statistically established broad improvement or a reproduction of LeanHammer/LEVER. Retrieval and typed application complement the cheap symbolic portfolio; the simpler premise-aware arm was less costly than the typed hybrid on this run.

The recovered 8B proofnet-264 candidate was executed after conservative whole-line comment masking. Lean rejected it for failure to synthesize a normality instance. The original 0/3 GPU regression is unchanged; the earlier rejection at extraction had hidden this elaboration failure.

The compressed artifacts preserve exact screen data, independent replay certificates, axiom reports, per-arm timings and budgets. The artifact SHA-256, experiment configuration and run commit are in summary.json. The CPU run's frozen cohort matched the previously committed cohort exactly. Next: add typed premise applicability checks and bounded tactic repair, then compare real typed state reconstruction/caching and Levin-inspired/NLUS scheduling under shared matched budgets. Neither this pilot nor the synthetic scheduler demonstrates a general frontier-scale advantage.

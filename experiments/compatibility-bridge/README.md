# Compatibility-aware bridge replay

December 24, 2026. External equational implication benchmark, CPU-only Lean 4.34.0. No Mathlib, model inference, training, or paid cloud compute.

## Hypothesis and methods

We combine verified intermediate statements (Riemann-8K process supervision), scoped applicability (shared-context compatibility), compact proof reuse (Alpöge/Sernau and proof compression), and verification-conditioned retries (APRIL). This is a narrow symbolic operationalization rather than a replication of any paper. In particular, no hidden reasoning traces are used. References:

- [Riemann-8K](https://arxiv.org/abs/2612.32252)
- [Don't Eliminate Cut](https://arxiv.org/abs/2602.10512)
- [APRIL](https://github.com/uw-math-ai/lean-error-correction)
- [Tao's Equational Theories project](https://github.com/teorth/equational_theories)
- [Tao's mathematics-distillation challenge](https://terrytao.wordpress.com/2026/03/13/mathematics-distillation-challenge-equational-theories/)

From the pinned Equational Theories Project revision c680a76783d26778c910823416cc40a48df7518d, extract 97 positive implication declaration names in Subgraph.lean whose law numbers are within the published 4,694-equation inventory. The script reads declaration names, not proof bodies; it renders equation statements as universal binary-operation laws on Type. It does not import any upstream proof implementation. The original theorem IDs and source hashes are in manifest.json.

Before proof attempts, select three consequent families by a deterministic hash among families with at least two non-singleton antecedents (39, 381, 43), reserve every implication into these families, then hash-split other edges. This yields 50 library construction targets, 31 held edges and 16 held-family targets. A family here means a consequent equation, not an entirely separate mathematical domain or antecedent. Ten additional published negative implications are independently checked by finite operation-table search and Lean's kernel reduction of decide. The negative cohort is selected for finite witness availability, not a random sample of negative implications.

Each policy receives up to three distinct theorem elaboration attempts at 20,000 heartbeats each, stopping at the first independently admissible success. This is a maximum per-attempt budget, not measured equality of wall time or tactic operations; some policies have fewer than three unique candidates. The full shared slate is actually evaluated offline and policy early-stops simulated from its verified outcomes. Library preparation (50 extra attempts) is not included in online attempt counts. All strategies have the same first attempt: exact instantiation and symmetry of the premise, then grind only. Alternatives:

- Generic: vary grind generation and E-matching bounds with no bridge.
- Unfiltered: rank verified bridge consequents by structural similarity; apply the top two individually without antecedent screening.
- Compatible: require an exact source law and reachable chain (maximum two checked edges), rank by consequent structure, then apply top candidates individually.
- Graph-all: exact graph path if possible, otherwise pass all reachable facts to grind; final generic fallback.
- Fusion: try the best compatible fact following failure, then the top two jointly if distinct. This is failure-conditioned fallback, not a learned diagnostic policy.

Each successful bridge is replayed in a clean Lean file, using only standard axioms. Test certificates are re-elaborated separately with a clean bank and no failed theorem declarations. Lean checks the original rendered law statements, not perturbed goal types. The held implications are already known upstream; no new mathematics is claimed.

## Results (strengthened direct control)

| Policy | Held edges | Held consequent families | Total true | Positive attempts | False accept / 10 |
|---|---:|---:|---:|---:|---:|
| Generic | 29/31 | 14/16 | 43/47 | 55 | 0/10 |
| Unfiltered | 29/31 | 14/16 | 43/47 | 55 | 0/10 |
| Compatible | 30/31 | 16/16 | 46/47 | 50 | 0/10 |
| Graph-all | 30/31 | 16/16 | 46/47 | 51 | 0/10 |
| Fusion | 30/31 | 16/16 | 46/47 | 50 | 0/10 |

43 of 50 library targets certified. 402 distinct shared evaluation plans; 46 unique final goal certificates, 43 bank certificates, 10 independent countermodels. Outputs show that compatibility and an ordinary proof-graph baseline capture the entire accuracy gain; the fusion produces no additional accepted goals over either. These are paired observations on a small benchmark, not statistically established generalization. Upfront library construction means there is no end-to-end cost advantage shown.

Three recovered implications:
- 41 -> 381 via 41 -> 3722;
- 3744 -> 381 via 3744 -> 3722;
- 3744 -> 4512 via 3744 -> 3722.

Each uses its certified Equation3722 intermediate as a local premise, with the original premise still in scope. Their direct counterparts, and the remaining unsolved 953 -> 2, fail even when the unassisted generic attempt gets 60,000 heartbeats and generation/E-matching bounds of 12 (StrongDirect.lean; all produce sorryAx and are rejected). This file intentionally contains unsuccessful attempts and is **not** a certificate. A stronger search algorithm could still solve them.

The first pilot omitted generic exact hypothesis instantiation; 16 singleton-antecedent targets consequently failed artificially. It was retained under pilot/ as a development record, not the headline comparison. After strengthening both library construction and the generic first attempt, generic rose from 26 to 43 and fusion from 29 to 46. The three recovered targets persisted. This correction and the extra direct-budget test were chosen after seeing pilot outputs; a fresh external cohort is needed to validate the design without this adaptation.

## Reproduce

With Python 3 and Lean 4.34.0 (official release commit 293d5d0c0c3f3dded4688b3ccd6a33939ac5102b), run in this directory:

```sh
python fetch_inputs.py
LEAN=lean python fusion.py
lean BridgeBank.lean
lean Certificates.lean
lean Countermodels.lean
```

Outputs results.json, manifest.json, and Lean files contain complete policies, case IDs, certificates, and finite witnesses. The eval_*.lean files generated during reproduction deliberately contain failed attempts and are not certificates. The successful bundle and finite countermodels must exit 0 and contain no nonstandard axioms. Keep the upstream source pin and license. No upstream proof bodies are redistributed; equations and theorem identifiers are derived from the Equational Theories Project (Copyright 2025 Contributors of the Equational Theories Project, Apache-2.0; see UPSTREAM-LICENSE). ZetaReplay generated transformed law declarations, proof attempts, controls, and results.

## Next gate

Freeze a harder, disjoint external cohort before bridge extraction, compare against saturation/superposition and proof-graph search, use explicit shared metavariable unification rather than only law-ID compatibility, and learn bridge utility from training families without reading test proof bodies. If exact graph/compatible retrieval keeps matching the fusion, do not pay for joint repair. The current results do not establish neural reasoning improvement or frontier performance.

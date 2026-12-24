# Cross-family bridge transfer and proof-trace reconstruction

Follow-up to compatibility-aware bridge replay, 2026-12-24. CPU-only Lean 4.34.0 and Vampire 5.1.2. No model weights trained and no paid compute.

## Corrected benchmark provenance

The initial candidate selection was from the Equational Theories Project's Austin list. Its arrow is a finite-magma implication, not an unrestricted-magma theorem: [upstream blueprint](https://teorth.github.io/equational_theories/blueprint/infinite-magma-constructions-chapter.html), [registry PR](https://github.com/teorth/equational_theories/pull/1263). We independently ran the frozen 48 cases as a stress test and found no unrestricted Lean proof under any policy; Vampire reported 30 CounterSatisfiable and 18 Unknown. This is not a positive theorem benchmark, and these cases are excluded from the performance denominator. The ten independent two-element controls were verified in Lean. Infinite countermodels from the Austin list were not independently reconstructed. See austin_audit.json.

The actual positive benchmark freezes 48 known unconditional theorem declarations (16 source equations, three targets each) from the pinned upstream [VampireProven files](https://github.com/teorth/equational_theories/tree/c680a76783d26778c910823416cc40a48df7518d/equational_theories/Generated/VampireProven), first three files. The selection uses theorem names only, not proof bodies. Neither endpoint has appeared in the previous compatibility experiment or in the initial Austin selection. Equation-ID families are held out, not entire mathematical domains. The 354 eligible declarations were sampled by a deterministic source/target hash before running any proof attempts. Frozen IDs and source hashes: frozen.json. Ten additional negative controls have independently kernel-checked two-element countermodels.

This cohort is deliberately drawn from known Vampire-generated proofs, so it is biased toward Vampire and not a representative general reasoning benchmark.

## Matched bridge utility experiment

Train a small utility table from the 72 prior non-singleton positive cases. On 11 failed direct development goals, probe the ten most frequent verified bridge consequents from the previous bank. Check every source→bridge proof and every bridge-assisted conclusion in Lean. Six rescue observations; five involve law 3722 and one law 4512. Rank using smoothed rescue frequency or distance-weighted conditional rescue frequency. No positive test proofs enter training.

All methods use a fixed seven-attempt cap, each 20,000 heartbeats, charging both the probe and the application. Direct baseline varies grind settings and exact hypothesis instantiation; a wide direct control gets 140,000 heartbeats in one call. Shared-offline candidate results simulate early stops; the upper budget is matched, not wall-clock time. Bounded batch splitting with eight-second leaf timeout; diagnostic collection disabled. Vampire CASC single-core, two seconds per goal, is a separate reference; its results are not Lean certificates without reconstruction.

| Policy | Certified positive / 48 | Positive attempts | False accepted / 10 |
|---|---:|---:|---:|
| Generic | 12 | 264 | 0 |
| Wide direct | 12 | 48 | 0 |
| Structural bridges | 12 | 264 | 0 |
| Learned global utility | 13 | 264 | 0 |
| Conditional learned utility | 13 | 264 | 0 |
| Frequency-ranked bridges | 14 | 256 | 0 |
| Vampire reference (SZS Theorem) | 48* | separate budget | 0 |

*Prior to replay, a Vampire proof status is not a Lean-certified result. All ten negative reference cases remained Unknown, not classified as countermodels by Vampire within two seconds. Four freshly verified source→bridge laws and two bridge-assisted positive proofs were found; 26 distinct final direct/wide/bridge certificates rechecked in one clean process. The learned rule lost one proof relative to frequency: it over-weighted law 3722 from only 11 hard development examples. Both learned variants rescue 1636→3460, frequency additionally rescues 1636→308. This falsifies a broad learned-ranking advantage for this transfer setup.

## Additional proof-trace fusion (post-hoc, separate from matched-budget test)

Rather than replaying tactics, parse Vampire's public generated TPTP positive unit equality proof steps, expand definitional constants, preserve Skolem witnesses as the goal's fixed variables, and reconstruct single-step equalities using first-order unification, exact theorem application, congrArg and Eq.trans. Shared variables must unify consistently. Unsupported steps are skipped, never postulated. Re-elaborate the unchanged target statements in Lean. This is guided proof reconstruction from an external prover, not discovering a proof without its trace.

- 43/48 proofs reconstructed and accepted by Lean. All 43 have **no axioms** (even no propext, classical choice, or quot sound).
- 767 intermediate equality steps; 6–47 per certified proof.
- Fresh process replay produced byte-identical certificates and result summaries on two runs with fixed reference traces.
- Combining this arm with the 14 frequency-bridge proofs covers **47/48** distinct targets (97.9%). The outstanding target is 1687→3316. This union is a post-hoc tool-assisted portfolio, not a seven-attempt matched result or a new standalone model.
- All 10 negative controls independently kernel checked; no solved status from any bridge policy or Vampire. The reconstruction arm is only run for supplied proof traces on positive targets; no negative proof trace was available.

Current implementation supports positive unit equations, substitutions and single superposition, not general clauses or arbitrary Vampire proof rules. A separate established implementation, [VampireHammer](https://github.com/vprover/vampire-hammer), reconstructs much broader classes; no novelty or superiority over it is claimed. The next gate is to distill verified trace intermediates across unseen problem families while comparing with the full reference prover, and evaluate an external proof benchmark outside equational algebra.

## Reproduction

Use Lean 4.34.0 (release 293d5d0c0c3f3dded4688b3ccd6a33939ac5102b, Linux archive SHA256 caaa98356098c85dc0fcbbd28e1ec66f39eb6551829972b752ff20e1286b646b) and Vampire 5.1.2 (ace333a, Linux X64 zip SHA256 133311fd46ec79e43bb36e8d6376e955094f0d7587f83053dc3e364eb269009e). Run inside this directory. If reproducing search, copy the previous experiment's manifest.json/results.json to this directory; these are the immutable inputs from the parent branch, not the new outputs.

```sh
python fetch_inputs.py
cp ../compatibility-bridge/{manifest.json,results.json} .
LEAN=lean VAMPIRE=vampire python transfer.py
LEAN=lean python replay_fast.py
```

The archive preserves outcomes, the exact reference TPTP inputs/outputs, all final Lean certificates, and run logs. To verify the certificates without regenerating traces:

```sh
unzip evidence.zip -d evidence
lean evidence/Certificates.lean
lean evidence/Countermodels.lean
lean evidence/FastReplayCertificates.lean
```

Source equations and theorem identifiers are derived from the Equational Theories Project (Copyright 2025 Contributors of the Equational Theories Project, Apache-2.0, see UPSTREAM-LICENSE). No upstream proof implementations are redistributed. TPTP traces are locally generated output from the official Vampire release. The new trace-driven reconstruction and experiment runner are ZetaReplay implementation work.

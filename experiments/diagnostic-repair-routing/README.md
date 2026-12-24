# Bounded diagnostic routing for local proof repair

A CPU-only mechanism ablation, **not** a new trained prover, a Mathlib
benchmark, or evidence of autonomous mathematical discovery.

The latest prior ZetaReplay external symbolic portfolio recovered 3/21
elaborated ProofNet-Verified targets versus 2/21 for the generic baseline;
hundreds of previously used typed applications and learned retrieval
proposals had little effect on final proof count. The next discriminating
question here is whether a compiler rejection can route a *fixed* small slate
of candidate repairs better than syntax alone, while keeping kernel
acceptance and complete generic tactics as independent checks.

## Results

All 24 initial proposals were rejected. Six repair templates were fixed before
held evaluation; when the initial proposal duplicated a repair, that repair
was removed. There were four separate calibration cases and 24 held authored
cases fixed before the calibration diagnostics were inspected: 16 true cases
(four each in equality symmetry, conjunction projection, function application,
and equality rewriting), and eight logically false controls.

| Repair attempts after first rejection | Diagnostic routing | Syntax-only fixed ordering | Uniform blind ordering (expected) |
|---|---:|---:|---:|
| 1 | 16/16 | 8/16 | 2.8/16 |
| 2 | 16/16 | 12/16 | 5.6/16 |
| 3 | 16/16 | 14/16 | 8.4/16 |

Both the generic whole-goal Lean portfolio and a strengthened conventional
portfolio requiring each alternative to close all goals solved **16/16** true
goals, with one outer proof attempt each. Diagnostic routing did **not**
increase the solve rate against these generic controls. The result is a
ceiling effect on elementary goals selected to exercise the declared repair
families; we do not infer a broader mathematical reasoning gain. Generic
tactics can execute multiple/internal search steps per outer attempt, so
these budgets do not equate internal tactic work.

All eight false goals were rejected by every arm. Their negations were
separately proved in [countermodels.lean](countermodels.lean), with no axioms.
The main experiment made 24 initial, 138 distinct repair, and 24 generic
candidate calls. All 32 accepted repairs/generic proofs were replayed in
new Lean processes (16 repair certificates plus 16 generic certificates);
there were no replay disagreements or timeouts. The strengthened generic
control added 24 candidate calls plus 16 successful independent replays.
Four calibration calls and one separate countermodel compilation were used.
Elapsed main-pilot time was 59.921304 seconds with three workers; generic
control and countermodels were separate experiments. No GPU or model inference
was used, and the full-slate ablation time is not a measured policy speedup.

## Method and controls

The actual first Lean error is captured as data. The only input to the
routing function is the initial candidate, diagnostic text, and allowed
candidate slate. Case ID, statement, family, truth value and expected answer
are not provided to it. The fixed rules inspect shallow pretty-printed
mismatches (e.g. a reversed equality or the expected projection of a
conjunction), implications/universal types, or a failed rewrite match. A
non-recognized diagnostic defaults to the syntax-only order. The code is
intentionally not a Lean expression parser: parentheses handling and printed
operator tests are limited. Printed-text ranking may be wrong when notation,
coercions or dependent terms obscure type structure.

Both diagnostic and syntax-only orders rank identical candidates, with
identical per-candidate limits. The blind comparator is the exact expected
number of accepted targets under uniform sampling without replacement:
for n candidates of which m independently verify,
`1 - binom(n-m,k) / binom(n,k)` for k <= n-m, otherwise 1. This is a
counterfactual expected value from exhaustively checked candidate slates,
not a sampled run; all ranks are measured after the common initial rejection.
No acceptance data were used to alter the routing or cohort. The auxiliary
conventional closed-portfolio control was authored before inspecting the
held results. There is exactly one verified repair in each true-case slate,
and none in the false-case slates.

Candidate proofs are fixed, non-generative tactic strings, inserted into
the unchanged statement under the same `import Lean` and 50,000-heartbeat
cap. Per-process timeout is 15 seconds. A success needs return code zero,
an explicit acceptable axiom report, no `sorryAx`/admission warning, and
independent fresh-process recheck. The raw records include full diagnostics,
per-attempt timing and exact certificate source.
The eight negative controls are deliberately countermodelable, not difficult
unproved conjectures. Every negation is compiled against the exact universally
quantified control signature.

## Prior research and scope

- Deng et al., [Fix, Not Just Resample: Bounded Compiler-Guided Repair in
  Lean 4](https://arxiv.org/abs/2610.26942v1), motivates bounded compiler
  feedback after failed actions. The paper studies trained tactic repair on
  actual benchmarks, whereas our six-template routing operates only on
  elementary authored cases. [alphaXiv](https://www.alphaxiv.org/abs/2610.26942)
  was checked but inaccessible in this session; the arXiv source was read.
- [Lean tactic reference](https://lean-lang.org/doc/reference/latest/Tactic-Proofs/Tactic-Reference/)
  documents exact, apply, rewriting and solve_by_elim; the actual experiment
  uses a pinned official Lean release, not the mutable reference's version.
- [Goedel-Prover-V2](https://github.com/Goedel-LM/Goedel-Prover-V2) documents
  verifier-guided self-correction and [Goedel-Prover-V3](https://github.com/princeton-pli/Goedel-Prover-V3)
  uses repeated feedback on unchanged theorem files. Our static CPU slate is
  intentionally much narrower; no reproduction of their systems or claims.
- [Lean validation guidance](https://github.com/leanprover/downstream-lean4/blob/master/reference-manual/Manual/ValidatingProofs.lean)
  motivates fixed signatures and checking dependencies rather than treating
  generated proof text as success.

A good next accuracy experiment is a pre-frozen cohort of genuinely external
Mathlib statements (disjoint from all existing case IDs and normalized
statements), classified failures, and bounded repair vs equally budgeted
ordinary search and the incumbent premise-symbolic portfolio. Include cases
where generic tactics do not already saturate; report both positive and
negative transfer and timing. Do not tune from this new held cohort. This
pilot cannot replace that gate and does not show a proof-transfer solution.

## Reproduction

Official Lean 4.34.0 Linux x86_64 release, executable reports commit
`293d5d0c0c3f3dded4688b3ccd6a33939ac5102b`. The release asset
`lean-4.34.0-linux.tar.zst` (580,367,391 bytes) was checked against the
official release metadata SHA-256
`caaa98356098c85dc0fcbbd28e1ec66f39eb6551829972b752ff20e1286b646b`.
No Mathlib dependency.

From this experiment folder, with an absolute path to the pinned executable:

```sh
python3 pilot.py --lean /absolute/path/to/lean --calibration --out calibration.json
python3 pilot.py --lean /absolute/path/to/lean --out results.json
python3 conventional.py /absolute/path/to/lean conventional.json
/absolute/path/to/lean countermodels.lean > countermodels.log
python3 -m unittest -v test_rank.py
```

All six Python regression tests passed. Results are deterministic in verdict
and routing; elapsed time and diagnostic paths may vary across systems.
The held cohort is bound by SHA-256
`1c72cbdcdee0fd82977bf748f027c9038c3fae1e0a3ea691788e2ce0c93b5a91`.
Raw result files include independently checked proof certificates; they must
be replayed rather than assumed valid from reported metrics alone.

# Mechanism library and recursive proof composition

Two CPU-only Lean 4.36.0 experiments, inspired by [DreamCoder's library induction](https://arxiv.org/abs/2006.08381), [TacMiner](https://arxiv.org/abs/2503.24036), and [AlphaProof Nexus's verified proof reuse](https://arxiv.org/html/2605.22763v1). See the [frontier research review](RESEARCH.md). No Qwen checkpoint was trained or evaluated.

## 1. Proof abstraction and auxiliary lemma acquisition

Re-elaborate archived ZetaReplay proofs from three pre-existing certificate files at source commit `b7db1d359705a59373c960455e5c70b6299f31fd`. Audit named declarations, deduplicate identical statement/body pairs and select the supported induction/simplifier forms. The resulting library contains 26 distinct eligible verified examples: 15 induction-plus-case-analysis motifs, 7 induction motifs and 4 simplifier closures. Recurring Lean-core premise names and an additive append schema (two prior verified proofs, qRightsAppend and qDownsAppend) form typed slots. The little interpreter adapts induction binders, constructor cases, and the available definition names; it does not recover arbitrary tactic syntax or losslessly compress all training proofs.

[Holdout](holdout.json): twenty newly authored true universal goals, five each from four families (recurrences, instruction lists, branching trees, and composition over a new token list), plus four false generalizations with independently verified concrete counterexamples. None was imported into the source library. Recurrences and list induction are structurally related to training; branching trees change the induction topology and composition explicitly requires an auxiliary law. This is an authored, narrow CPU benchmark, not an independently held-out public theorem benchmark. Two pre-scoring syntax fixes qualified constructors and negative-control terms; the final holdout hash was frozen before any target proof attempts.

Every arm has at most six separate Lean proof calls per target, the same definitions, a 150,000-heartbeat budget per call and 12-second subprocess cutoff. All proofs preserve the exact target statement and must pass `#print axioms` (allowing only `propext`, `Quot.sound`, `Classical.choice`). A `sorry` canary and positive kernel canary are required. The learned library arm pays calls for proving the proposed helper, and rechecks the helper together with the target. It learns the additive schema from train only, proposes a typed lemma for a visible unary list-to-Nat function, and then tries to use it. No cached test proof is supplied. Each held-out target is solved separately.

| Arm | Verified true goals | First-call solves | Calls on 20 true goals | False goals accepted |
|---|---:|---:|---:|---:|
| Primitive tactic slate | 4/20 | 1 | 115 | 0/4 |
| Strong generic induction | 15/20 | 10 | 50 | 0/4 |
| Lexical literal replay | 0/20 | 0 | 120 | 0/4 |
| Learned tactic skeleton ordering | 15/20 | 15 | 45 | 0/4 |
| Dependency-order corruption with same fallback | 15/20 | 0 | 85 | 0/4 |
| Learned skeletons + checked auxiliary library | **20/20** | 11 | **37** | **0/4** |

The literal replay is intentionally weak because source-specific definitions are unavailable in a fresh environment. The stronger comparator is generic induction with target definitions, which ties the macro arm on final solves. Its six-call budget and shared definitions matter; the primitive slate prioritizes generic closers before induction. The corruption arm deliberately inserts arithmetic solving before simplification and uses the same strong fallback. It is not a randomized frequency-matched corpus control.

The five extra solves are all composition goals. The no-library arms failed all five, whereas the library arm proved the needed append lemma and then solved each target in two calls, without importing a corresponding target proof. This demonstrates an application/decomposition benefit in a controlled family, not a learned model's general mathematical intelligence. It does not yet accumulate newly generated helpers across future tasks, and some unnecessary helper attempts cost calls on instruction-list goals. Use support-only feedback and an untouched confirmation set to test persistent library growth next.

## 2. Reverse-engineered proof operator: from binary to multi-input composition

Start with ZetaReplay's prior verified `zrPairTruncate` proof and `zrTruncate` leaf lemma. Extract the witness pattern and three rewrite names from that actual proof. Treat the two-input proof as a typed operator: decompose membership in a sum into child witnesses, prove each bounded child recursively, and reassemble the original relation. Compile the mechanism at novel expression-tree shapes (left, right, balanced) and arities 3, 4, and 5. The finite absence check is separately executed by Lean, and known-present examples serve as false absence controls.

Initial development run on different base tuples failed: the source proof's global `simp only` recursively unfolded nested memberships, destroying the typed interface expected by composed subproofs. Retain the failed artifacts. Diagnose one development goal and focus the learned rewrite at the outer node, preserving child membership interfaces. Freeze a new confirmation cohort with different bases and targets before running it. This is a hand-engineered operator compiler/repair inspired by the source; it is not an automatically trained neural planner.

On the confirmation set, default Lean recursion depth excluded four arity-five finite absence certificates. Preserve that run and rerun the identical cohort with `maxRecDepth 8192` for *all* arms and the finite gate, retaining the 150,000-heartbeat and time caps. All sixteen finite certificates then passed.

| New arity | True gaps | Primitive tactics | Flat binary replay | Recursive composed operator |
|---|---:|---:|---:|---:|
| 3 | 4 | 0 | 0 | 4 |
| 4 | 4 | 0 | 0 | 4 |
| 5 | 4 | 0 | 0 | 4 |
| Total | 12 | 0 | 0 | **12** |

All four known-present false absence statements were rejected by every arm. The primitive slate attempted four calls per true gap (48), while flat and recursive compilation each attempted one (12). All arms used identical checked definitions and existing leaf and pair lemmas, including the compiler's leaf primitive. The independently checked proof is universal over every digit depth for that fixed choice of target, bases and expression tree. The result is bounded to this arithmetic construction and says nothing about the original open Erdős density problem.

## 3. Reproducibility

```sh
LEAN=/path/to/lean-4.36.0/bin/lean
python -m unittest discover -s tests -p test_mechanism_library.py -v
python -m discovery.mechanism_library --lean "$LEAN" --out /tmp/zeta-mechanism-run
python -m discovery.mechanism_compose --lean "$LEAN" --out /tmp/zeta-compose-run
python -m discovery.audit_mechanisms --lean "$LEAN"
```

The last command rebuilds stand-alone certificate bundles from the committed archives and re-elaborates them independently: [MacroCertificates.lean](MacroCertificates.lean) (24 theorem and refutation audits) and [ComposeCertificates.lean](ComposeCertificates.lean) (28 finite and universal audits). All passed. The compressed archives retain every candidate, failure classification, and successful proof source.

- [Training motifs](library.json), [frozen holdout](holdout.json), [macro runs](results.json.gz)
- [Extracted operator](compose-operator.json), [confirmation cases](compose-cases.json), [confirmation runs](compose-results.json.gz)
- [Development failures](compose-development-results.json.gz), [initial recursion-depth run](compose-recdepth-default-results.json.gz)

## What this suggests

Use ZetaReplay to build and test a proof-mechanism library rather than treating raw successful tactic sequences as the only replayable signal. Compiler-induced contextual rewrites, cached checked subproofs, and typed recursive application address the application bottleneck exposed by the earlier textbook diagnostic. Next, integrate the exact-state oracle and test on frozen independent textbook problems, including jointly supplied/retrieved premises and a learned-vs-handcrafted application control. Only then train a new model policy on accepted source/discovery traces; success on this authored benchmark does not license an LLM transfer claim or a claim of exponential progress.

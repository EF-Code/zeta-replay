# Learned tactic policy on live Lean proof states

This experiment integrates the frozen retrieval-augmented ReProver ByT5-small
checkpoint (299,637,760 parameters; [model](https://huggingface.co/kaiyuy/leandojo-lean4-retriever-tacgen-byt5-small),
[paper](https://arxiv.org/abs/2306.15626)) with the existing LeanStateSearch
retriever, and exports actual successor states for every admissible tactic
trial. See the [component research map](RESEARCH.md) and the
[ZetaReplay research protocol](../../docs/RESEARCH_PROTOCOL.md).

## Protocol

- ProofNet-Verified revision `57c4e00534b242138713909050dcaf2162e34c4b`,
  Lean 4.34.0 and Mathlib from the pinned Lake manifest. Freeze 12 statement-only
  targets, two per textbook, excluding all earlier 36, 18, 12 and 18 cohorts
  and their normalized duplicate statements. Preserve elaboration failures.
  No reference proof body or human-nominated hint appears in the fresh arms.
- All three learned arms use the identical frozen checkpoint, three deterministic
  beam proposals, at most three expanded nodes and nine submitted candidate
  tactics, 96 generated tokens and a 1,152-byte proof-state-plus-premise input
  cap. Use the same conservative single-tactic admission filter. The state-only
  arm is a no-context ablation of the retrieval-augmented checkpoint, not a
  separately trained baseline. A model output truncated without EOS is rejected.
- Coarse-context selects the four highest symbolic candidates from a union of
  three 32-result lanes. Neural-context selects four from the **same** pool,
  reranked by the frozen 67M LeanStateSearch model on the first current open goal
  at every search expansion. The generator sees all actual open goals. Both use
  the same input packing rule; a long premise may be skipped rather than
  truncate the current proof state. This experiment does not perform a full
  dense-catalog lookup or train an updated neural weight checkpoint.
- The search uses cumulative negative sequence log probability (goal count
  is only a tie break). Each expansion replays its exact prefix in a fresh
  Lean process, saves the resulting tactic state, and independently tests the
  proposed alternatives by restoring that state. Model scores are heuristic;
  no printed-state equality is trusted as proof equivalence.
- An observed closed goal is only a candidate. Independently recompile the
  complete original theorem and generated tactic sequence and require allowed
  axiom dependencies. The conservative tactic filter reduces the execution
  surface; it is not a general sandbox or a guarantee that any accepted tactic
  is valid. Lean verification is mandatory.
- Also report the existing generic symbolic policy at 64 actions. It is a
  stronger-budget reference, not a matched inference-cost comparator. Search
  action count, prefix-replay cost, generation time, and proof outcomes are
  recorded separately.

## Result

| Policy | Accepted fresh proofs | Generated proposals | Submitted tactics | Lean-applied tactics | Nonroot expansions |
|---|---:|---:|---:|---:|---:|
| State only | 0/10 | 48 | 37 | 7 | 6 |
| Coarse premise context | 0/10 | 48 | 40 | 12 | 6 |
| Neural premise context | 0/10 | 48 | 39 | 9 | 6 |
| Generic symbolic (64-action reference) | 1/10 | — | — | — | — |

Of 12 frozen targets, 10 elaborated. The single generic success was
ProofNet 186, verified as `exact RingHom.injective φ`; its explicit certificate
is included. All three learned candidates had **zero complete proofs** at
the small, frozen budget. The dynamic retriever changed its premise set at
all six neural nonroot expansions. The proposer generated 144 total
candidates, 116 were submitted and 28 applied; none closed a fresh theorem.
There were 20 unknown-identifier and 25 type-mismatch failures across the
three arms. The remainder of the failed tactics had other diagnostics.
The state-only, coarse and neural arms took 62.0, 76.7 and 81.5 seconds of
model generation respectively, excluding parallel waiting and Lean checking;
656 candidate premise embeddings took 34.9 seconds on CPU. These are
single-run measurements under concurrent scheduling.

The plumbing works, but the older, small checkpoint is not effective on this
cohort under these resource constraints. ReProver often emitted unknown names,
poorly typed actions, or repetitive/truncated strings. This result does not
assess its published benchmark, a separately trained state-only checkpoint,
larger beams, or contemporary whole-proof models. It also does not imply that
neural retrieval is universally worse: this is a paired small-cohort
comparison with a root-shortlist restriction and an approximate local
premise-text representation.

Development canaries: both `n + 0 = n` and `0 + n = n` were accepted
without or with a supplied appropriate premise. The two autonomous logic
canaries did not solve, and the false statement `(0 : Nat) = 1` was rejected.
After a **supplied and Lean-checked** `intro hP hQ`, the frozen policy
generated `exact ⟨hP, hQ⟩` and the complete two-step theorem passed independent
Lean checking. The neural-retrieval variant also closed this conditioned
canary. On its six-declaration pool the score of `And.intro` changed from
0.3631 at the original goal to 0.5299 after the prefix; rank order was
unchanged. The arithmetic and conditioned examples are development tests,
not external transfer.

Re-extraction independently checked the explicit prior textbook certificates
and recovered two prior-development state/action transitions. It also
recovered the two transitions of the conditioned canary, labelled separately.
The fresh evaluation quarantine is empty. There was no parameter update or
new positive training example from the failed fresh experiment.

**Decision:** retain the actual-state neural policy interface, but do not
promote this 300M checkpoint as a stronger ZetaReplay solver. The next
discriminating experiment is a contemporary full-proof model (e.g.
[Pythagoras-Prover-4B](https://huggingface.co/Pythagoras-LM/Pythagoras-Prover-4B))
with a bounded verifier-guided blueprint/refinement loop, compared against
the fixed symbolic baseline and this small learned policy on a newly frozen
cohort. Inspect proof-plan output, verify each auxiliary theorem independently,
and separate model scaling from search budget. GPU compute or a verified
quantized CPU checkpoint is needed for a practical larger-model run;
no paid GPU job has been launched.

[Summary](summary.json) · [full outcomes](results.json.gz) ·
[dynamic canary](dynamic.json) · [conditioned canaries](conditioning.json) ·
[prior replay](prior-development.json) · [conditioned replay](conditioning-replay.json).
Four new focused unit tests passed; both explicit certificates independently compiled.

## Reproduction

Provision the pinned Lean/Mathlib environment according to
[the stateful experiment](../textbook-stateful). Compile `ProofSearch.lean`,
`ProofIndex.lean`, `NeuralPremises.lean` and `PolicyProbe.lean` into the
engine module directory, and rebuild the theorem-statement index.
Install the platform-appropriate PyTorch 2.7.1 wheel and Python dependencies
in `discovery/requirements-neural.txt`. Download both pinned public model
snapshots, using safetensors instead of executable model code.

```sh
python -m discovery.learned_policy \
  --lean /path/to/lean --modules /path/to/engine \
  --proofnet /path/to/ProofNet-Verified --index /path/to/index.jsonl \
  --model /path/to/reprover-tacgen --retriever /path/to/leanstatesearch \
  --out /path/to/run
```

Both model revisions and weights hashes are checked in source. `--stage prepare`
and `--stage evaluate` separate frozen data preparation from inference; a
CUDA-enabled model install can use `--device cuda`. The CPU proof processes
still require the correct compiled Lean library environment.

Three development canaries are separately executable:

- `python -m discovery.policy_canaries --model ... --lean ... --modules ... --out ...`
- `python -m discovery.policy_conditioning_canary --model ... --lean ... --modules ... --out ...`
- `python -m discovery.policy_dynamic_canary --model ... --retriever ... --lean ... --modules ... --out ...`

The supplied-prefix and manually supplied premise cases are development
diagnostics only; they do not enter external proof metrics. The false theorem
control must be rejected. `discovery.policy_replay` independently reconstructs
states for prior published proof paths, verifies their full scripts, and
exports transitions. Current evaluation successes are explicitly quarantined,
never silently fed into a training split.

ProofNet-derived statements are attributed to
[ProofNet-Verified](https://github.com/marcusm117/ProofNet-Verified), Apache-2.0;
the [upstream license](PROOFNET-LICENSE) accompanies the subset.

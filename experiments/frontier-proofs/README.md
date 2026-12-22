# Larger specialist proof models

See [the research map](RESEARCH.md) for the primary papers, official model
cards, code and quantized-model provenance. This experiment compares a
Pythagoras-Prover-4B Q4_K_M conversion with a Goedel-Prover-V2-8B Q4_K_M
conversion. CPU execution uses the same pinned llama.cpp binary, model
file digest checks, temperature zero, 640-token cap, 110-second generation
timeout, and the exact same frozen proof statements. This is a small
cross-model comparison, not an isolated parameter-scaling law.

## Verification protocol

Freeze one previously unused ProofNet-Verified statement per textbook by
a fixed hash ordering, avoiding the five preceding experiment cohorts.
The model receives only the trusted original statement and its imports.
The prompt requests a short proof plan followed by one fenced Lean proof.
A candidate must preserve the exact named theorem signature and close the
fenced code block. Generated imports and other declarations are discarded.
A conservative lexical guard rejects admissions, commands and unsafe/meta
constructs; the actual text is parsed as a single Lean term in a disposable
process. Independent ordinary Lean replay of the unchanged original theorem
must pass the axiom audit. No result is accepted solely on model confidence,
informal reasoning, or an apparent closed state.

There is also a 64-action generic symbolic reference, not a matched
inference-time comparison. Count elaboration failures separately, count
missing/truncated proofs as failures, and retain raw generation, timings and
verifier reports. The pinned ProofNet revision and environment are those of
the preceding [textbook experiment](../learned-policy). Training contamination
is not audited; the fresh cohort is new to ZetaReplay's published experiments.

## Controlled canaries

The 4B model generated a complete arithmetic proof including a local
auxiliary lemma. The earlier admitted draft in the same response was ignored.
The final proof parsed and then independently replayed with no axioms.
The [raw canary](canary.json) and [blueprint canary](blueprint-canary.json)
preserve the actual evidence.

The auxiliary lemma was manually lifted into a two-node typed dependency
graph. The blueprint gate checked each node with only declared ancestors
available and checked the complete final proof. A deliberately false
auxiliary theorem was rejected before the dependent proof was accepted.
This demonstrates a verification gate, **not** autonomous blueprint
generation or a frontier benchmark result. Five proof-extraction and four
blueprint unit tests passed.

## Matched CPU comparison

| Policy | Fresh Lean-verified proofs | Complete admissible proposals | Generation time (aggregate) |
|---|---:|---:|---:|
| Pythagoras-Prover-4B Q4_K_M | 0/3 | 0 | 219.3 s |
| Goedel-Prover-V2-8B Q4_K_M | 0/3 | 0 | 311.1 s |
| Generic symbolic (64-action reference) | 1/3 | — | — |

Three of six frozen candidates elaborated. The 4B checkpoint completed the
640-token generation budget for all three; the first two responses remained
in informal analysis, and the third included an admitted draft followed by
an unfinished revision. The 8B checkpoint consumed the token budget on
one and timed out at the 110-second generation cap on the other two.
No complete eligible model proof reached Lean. The symbolic reference
verified ProofNet 264 using a Mathlib normal-subgroup map theorem; its explicit
certificate independently checked. The raw outputs record model reasoning
errors and incomplete output, not merely failed final proofs.

The 4B reported decoding rates were 8.53, 11.42, and 13.47 tokens/s.
The 8B completed generation reported 8.96 tokens/s; timed-out processes did
not report a full timing summary. These are individual CPU timings, not
stable throughput benchmarks.

This is a budget-constrained **negative** result on a very small cohort.
It neither establishes that the 8B model is less capable than 4B, nor tests
the full-precision checkpoints at their published much larger budgets.
The plan-first format consumes the scarce generation budget, and parameter
count alone does not solve that interface problem.

A separate development diagnostic used proof-first prefix conditioning on
previously studied ProofNet 186, with a 128-token cap and 60-second timeout.
Both models again produced incomplete, unverified code (17.8 and 35.2 seconds).
The 4B output also incorrectly described an arbitrary field homomorphism as
the identity. This diagnostic is not an independent target or evidence that
a sufficiently provisioned proof-first policy would fail.

The next experiment should combine targeted state-specific premise retrieval
and compiler feedback with a larger inference budget, then use typed blueprint
nodes with restricted dependencies. Avoid scaling parameter count without
also supplying the reasoning and verification budget necessary to finish.

[4B raw results](results-4b.json.gz) · [8B raw results](results-8b.json.gz) ·
[proof-first development diagnostic](direct-development.json) · [summary](summary.json).

## Reproduction

Use the fixed Lean/Mathlib environment and ProofNet checkout from earlier
experiments. Compile `ProofIndex.lean`, `ProofSearch.lean` and
`FullProofAudit.lean` to the same module directory, and set LEAN_PATH.
Download the exact published GGUF files specified in the source and use
llama.cpp b13602 (Ubuntu x64 CPU archive SHA-256:
`d3a15bdda8b56d7559283a5cd88b2a63cc97e70a06c80ccbba32e5eeba58f4d4`).
Model files and runtime are not committed to the repository.

```sh
python -m discovery.frontier_proof \
 --lean /path/to/lean --modules /path/to/engine \
 --proofnet /path/to/ProofNet-Verified --llama /path/to/llama-completion \
 --model /path/to/pythagoras-q4.gguf --out /path/to/run4
python -m discovery.frontier_scale_compare \
 --lean /path/to/lean --modules /path/to/engine \
 --llama /path/to/llama-completion --model /path/to/goedel-q4.gguf \
 --primary /path/to/run4 --out /path/to/run8
```

The second command requires the completed, matching first cohort. Both model
runs write per-case records as each case completes. No paid compute is used.
ProofNet-derived statements are attributed to [ProofNet-Verified](https://github.com/marcusm117/ProofNet-Verified)
under Apache-2.0; the [upstream license](PROOFNET-LICENSE) accompanies the subset.

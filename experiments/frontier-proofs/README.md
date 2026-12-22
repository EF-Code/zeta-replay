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

## Preliminary 4B result

Three of six frozen candidates elaborated; the 4B checkpoint produced no
admission-free complete proof on any of the three, versus one generic
symbolic reference solve. The first two responses exhausted 640 tokens
during informal analysis, and the third included only an admitted draft and
an unfinished revision. The complete raw results are retained in
[results-4b.json.gz](results-4b.json.gz); these are budget-constrained negative
results, not claims about the full-precision model or its published benchmark.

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

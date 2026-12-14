# Mathlib proof repair pilot

This extends the authored repair fixtures to original Mathlib theorem
contexts. The experiment does not change the base model or adapter.

## Protocol

- Pin Mathlib v4.36.0 and its Lean toolchain. Check the exact working source
  bytes against Git before any extraction. Restrict selection to simple
  multiline tactic proofs at unambiguous source insertion points. Take the
  first eight eligible proofs per file under a deterministic theorem-ID hash.
- Insert private probe theorems immediately before the original declaration
  and attached attributes. Do not import the target module into the probe.
  Replay the original tactic body and verify its axiom dependencies. The
  original file still has to elaborate apart from explicitly measured probe
  failures.
- Generate once from the frozen Qwen2.5-Coder-1.5B base and once from the same
  base with the frozen ZetaReplay LoRA enabled. Prompts, generation limit,
  precision and device match across arms. The model sees the Lean state, not
  the original proof. A second, post-hoc prompt-format diagnostic embeds the
  same state in Lean comments and ends at a fresh example declaration. It
  uses the same two frozen models and decoding budget; it is not a new cohort.
  Inference runs with local safetensors files.
- Only admit a narrow single-line tactic subset from model output. Text
  rejected by that format gate is a separate outcome, not a Lean failure.
  Keep preference pairs for type mismatches and open goals only. Unknown
  names, other rejections and successful candidates are counted but not
  exported as preference negatives. Checked source truncations and a directional lemma mutation are tracked
  separately from model output. An open goal is not a bad intermediate
  search move; it fails here only when the request is a complete proof.
- Rotation, set products and finset powersets are the three training-source
  modules. Integer parity is a separate validation-source module. These are
  disjoint by source module, not guaranteed disjoint by underlying tactic.
  No prior ZetaReplay benchmark manifest or its labels are used as mining
  inputs. This is not a new held-out capability score, and Mathlib source
  might have appeared in foundation-model pretraining.

## Reproduction

From a clean Mathlib v4.36.0 checkout, obtain the cache for
`Mathlib/Data/List/Rotate.lean`, `Mathlib/Data/Set/Prod.lean`,
`Mathlib/Data/Finset/Powerset.lean`, and
`Mathlib/Algebra/Ring/Int/Parity.lean`. Set `LEAN_PATH` to the output of
`lake env printenv LEAN_PATH` from that checkout.

    python mine.py --mathlib /path/to/mathlib --lean /path/to/lean --out /tmp/zr-mathlib
    python infer_frozen.py --prompts /tmp/zr-mathlib/prompts.json --base /path/to/base --adapter /path/to/adapter --out /tmp/generations.json
    python mine.py --mathlib /path/to/mathlib --lean /path/to/lean --out /tmp/zr-mathlib --generations /tmp/generations.json
    # Repeat the three commands with a separate output directory and add
    # --prompt-style source to both calls to mine.py for the format diagnostic.
    python -m unittest -v

The frozen revisions and weight-file digests are recorded in the inference
receipt. Use the source-module labels for splitting and exclude checker
diagnostics from any training prompt. See NOTICE.md for source attribution.

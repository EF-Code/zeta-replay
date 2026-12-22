# Symbolic portfolio and extraction calibration

Two separable experimental entry points. The existing GPU records are immutable.

## Extraction experiment

Run `python -m discovery.extraction_calibration` from the repository root. It compares the unchanged extractor against a narrow whole-line comment normalization. It insists on the exact theorem signature, retains the previous guard and refuses to normalize ambiguous quote or block-comment contexts. This is not a complete Lean lexer. Neither eligibility nor a mathematically plausible argument is a proof certificate.

Static replay of the three archived 8B outputs found 0/3 eligible under the old policy and 1/3 eligible after normalization. That one was proofnet-264; the other two contain no complete fenced Lean blocks. All nine lexical controls passed. The experiment did not execute the model-produced tactic. Before crediting it, use the existing independent check and recompile the unchanged original statement in the pinned 4.34 environment. Do not change the recorded end-to-end 8B score.

## CPU portfolio

```
python -m discovery.symbolic_portfolio --lean /path/to/lean --modules /path/to/compiled-zeta-modules \
  --proofnet /path/to/pinned/ProofNet-Verified --index /path/to/type-index.jsonl \
  --out experiments/symbolic-portfolio/run-001
```

The driver freezes four candidates from each of six supported textbook families, excluding all previous development cohorts and normalized duplicate statements. It fails if that target cannot be met; screened attrition is recorded separately. No held-out reference proof bodies inform the slate. The four arms are the previous generic policy, local symbolic Mathlib portfolio, premise-selected symbolic portfolio, and typed hybrid. They share exact Lean prelude, manifest, 64 outer-action budget, a 30-second search and 30-second independent replay timeout. Solver tactic internals vary in cost, so outer actions are not a claim of equal compute; record actual wall time and search stats. The structural retrieval pass has a separately recorded cost. Arm order rotates, reducing systematic startup bias.

This is **not** a reproduced LeanHammer or Duper benchmark. The formal methodology is motivated by the authors' [Premise Selection for a Lean Hammer](https://arxiv.org/abs/2506.07477) ([alphaXiv](https://www.alphaxiv.org/abs/2506.07477)), [LeanHammer code](https://github.com/JOSHCLUNE/LeanHammer), and [Lean tactic documentation](https://lean-lang.org/doc/reference/latest/Tactic-Proofs/Tactic-Reference/). Next, pin LeanHammer v4.34 plus matching dependencies if feasible. A separate 4.35+ lane can use [Lake Comparator](https://lean-lang.org/doc/reference/latest/releases/v4.35.0/) as an extra check; use matching generic arm and manifest rather than equating a newer toolchain with archived 4.34 scores.

Status: syntax checks and mock deterministic cohort/portfolio controls passed; **no CPU Lean benchmark execution**, missing Lean binary and write-enabled workspace at the time of preparation. No newly certified proofs are claimed.


Integration check: the exact pinned ProofNet corpus was downloaded and the real selector produced 24 distinct cases (four per family). The earliest manifest stores IDs rather than statements; its duplicate-statement exclusions are already handled by `sc.eligible`. The frozen manifest is archived at `experiments/symbolic-portfolio/cohort.json.gz` (uncompressed SHA-256 `fe1c35f9a1fd03f439c5d42d7dbf75336b598c13214d096a8174eca84fe3f073`). The exact extraction calibration was independently rerun. The cloud Lean release download did not complete; no fresh Lean proof is claimed.

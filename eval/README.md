# Grid-path transfer pilot

This screen compares the published ZetaReplay LoRA with the same frozen Qwen
weights with the adapter disabled. Both use 4-bit NF4, the same base
tokenizer, prompt, 96-token cap and three attempts per goal (greedy and two
samples at temperature 0.7 and top-p 0.95, seeds 1729 and 2718). No tools,
proof feedback, retrieval or evaluation references are provided to either arm.
The prompt includes the definitions and Lean's goal state after the same
initial introductions. Only the proof body is generated.

The 12 newly authored statements use list-encoded down/right paths and the
count of right-before-down pairs, not the source module's `Finset` of squares.
Six near variants cover constructor equations, local turns and straight paths.
Six transfer tasks cover conservation, a global upper bound, concatenation and
indexed chains. Paired outcomes are reported by goal and tier. This small
diagnostic is not a representative held-out Lean benchmark or an independent
test of the full upstream theorem corpus.

Run `python eval/verify.py prepare eval/prompts.json` under Lean 4.36.0 to
check gold references and render the exact prompts. After free Colab
inference, use `python eval/verify.py score generations.json scores.json`.
No generated text is run in Colab. The local checker restricts candidate
syntax, gives each attempt a fresh file and counts only warning-free proofs
that have no axiom beyond Lean's standard axioms. Invalid output consumes an
attempt. Nothing is trained during evaluation.

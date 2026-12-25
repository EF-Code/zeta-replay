# Finite replay reinforcement-learning pilot

The verifier evaluates a bounded menu of trusted Lean actions against the 20 audited GridPaths reconstruction tasks, covering 42 states and 168 candidate edges. Only complete kernel-accepted proofs receive terminal reward 1. Twenty terminal edges pass, 22 edges continue a certified reference prefix, 125 are rejected, and one is a valid open state outside the table's coverage. That last edge terminates the replay without being called an invalid Lean proof. No candidate produced by a model is executed on the Colab host.

The 1.5B Qwen2.5-Coder base is frozen except for a rank-8 query/value LoRA adapter. A 40-episode REINFORCE pilot samples actions with shuffled labels, uses terminal reward, a moving baseline and entropy regularization, and compares the frozen and adapted policies on two fixed action-order seeds on the training tasks. Only public source data is used; derived goals and candidate blocks are generated locally and carried in a private notebook with the upstream notices. The table receipt records its hash.

This is a deliberately limited policy-selection control, not open tactic generation or a held-out proof benchmark. The action menu contains the reference action, and distractors are simple tactics, so improved scores could reflect menu heuristics or memorization. A transfer test requires disjoint theorem families and a live isolated verifier. The notebook records the adapter and report in the user's Drive, omits credentials, does not require an API key, and avoids quantized/CUDA-extension dependencies.

## Reproduce

With the existing pinned Lean/RH checkout and compiler:

```sh
python -m rl_env.replay_table --upstream /path/to/rh --lean /path/to/lean --lake /path/to/lake --output /path/to/colab-replay-table.json
python -m scripts.make_colab_replay /path/to/colab-replay-table.json /path/to/ZetaReplay_Finite_Replay_RL.ipynb
```

The table is not committed. See [Qwen model card](https://huggingface.co/Qwen/Qwen2.5-Coder-1.5B), [PEFT LoRA](https://huggingface.co/docs/peft/package_reference/lora), and [DeepSeek-Prover-V2](https://arxiv.org/abs/2504.21801) for context; this narrow pilot is not a reproduction of their result.

# GridPaths Colab pilot · 2026-12-12

A 20-step QLoRA smoke run completed on a free Colab Tesla T4. It used all
41 audited GridPaths transitions from 20 declarations. No row exceeded the
1,024-token limit. This is a training-pipeline check, not a proof benchmark.

| Setting | Value |
|---|---|
| Base model | `Qwen/Qwen2.5-Coder-1.5B` |
| Base revision | `df3ce67c0e24480f20468b6ef2894622d69eb73b` |
| Upstream Lean proof revision | `d2b019fd1a88c07003e3c33d0c2e890bf5d7190e` |
| Training JSONL SHA-256 | `5156d5602700c26dcb7cc1e565a1083ee6f943aed44fd0db1fd524fc38897404` |
| Seed / LoRA rank / learning rate | 42 / 16 / 0.0001 |
| Optimizer steps / gradient accumulation | 20 / 8 |
| Training loss at steps 1, 10, 20 | 3.2736 / 1.5625 / 1.3401 |

Each reported loss averages the sampled microbatches for that optimizer
step; the values do not represent a held-out loss curve. The run used
bitsandbytes 0.49.0 for CUDA 13.0.

The runtime opened the safetensors checkpoint and verified that all 392
named tensors were finite. The 72,101,688-byte ZIP passed its CRC check
and had SHA-256 `039669171a735dce746f49c07e26a941c1a2a44616d3aa15fc53a079873c752a`.
This verifies the artifact in the training runtime, not its publication.

The next comparison is the frozen base versus the adapter on fresh
lemmas, with identical proposal budgets and Lean as the acceptance check.

## Public release rerun

The follow-up Colab T4 run used the same audited dataset and 20-step
configuration. Loss at steps 10 and 20 was 1.5626 and 1.3406, respectively.
This release contains the rerun’s weights, not the unrecovered first ZIP.
The notebook verified byte-for-byte public downloads of all 17 files.

- [Dataset revision](https://huggingface.co/datasets/NewSonnet/ZetaReplay-ProofSteps/commit/2915058ff5385bc55d679f6530a17156220e680e)
- [Adapter revision](https://huggingface.co/NewSonnet/ZetaReplay-Lean-1.5B/commit/48679d2f79cead6bb205d1ad1353060295865d38)

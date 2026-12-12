"""Train an RH-only next-tactic adapter on one Colab CUDA device."""
from __future__ import annotations

import argparse
import hashlib
import json
import random
from pathlib import Path

BASE_MODEL = "Qwen/Qwen2.5-Coder-1.5B"
BASE_REVISION = "df3ce67c0e24480f20468b6ef2894622d69eb73b"
SOURCE_REPO = "https://github.com/leanprover-community/riemann-hypothesis"
SOURCE_REV = "d2b019fd1a88c07003e3c33d0c2e890bf5d7190e"


def select_train_rows(raw: bytes) -> list[dict]:
    rows = []
    seen = set()
    train_keys = set()
    reserved_keys = set()
    for line in raw.decode("utf-8").splitlines():
        if not line.strip():
            continue
        row = json.loads(line)
        if row["split"] not in {"train", "validation", "test"}:
            raise ValueError("unknown split")
        src = row["source"]
        if (src["repository"], src["commit"]) != (SOURCE_REPO, SOURCE_REV):
            raise ValueError("unexpected dataset provenance; fixture traces are not training data")
        state, tactic = row["goal_before"].strip(), row["tactic"].strip()
        if not state or not tactic:
            raise ValueError("empty goal or tactic")
        pair = (state, tactic)
        if row["split"] != "train":
            reserved_keys.add(pair)
            continue
        if pair not in seen:
            rows.append(row)
            seen.add(pair)
            train_keys.add(pair)
    if train_keys & reserved_keys:
        raise ValueError("train and holdout contain an identical goal/tactic pair")
    if not rows:
        raise ValueError("no eligible training rows")
    return rows


def encode(row: dict, tokenizer, max_length: int) -> dict | None:
    prompt = f"Lean 4 goal state:\n{row['goal_before'].strip()}\n\nNext tactic:\n"
    p = tokenizer.encode(prompt, add_special_tokens=False)
    a = tokenizer.encode(row["tactic"], add_special_tokens=False) + [tokenizer.eos_token_id]
    if len(p) + len(a) > max_length:
        return None  # Never truncate a proof state or a tactic.
    return {"input_ids": p + a, "attention_mask": [1] * (len(p) + len(a)), "labels": [-100] * len(p) + a}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("dataset", type=Path)
    parser.add_argument("--output", type=Path, default=Path("zetareplay-adapter"))
    parser.add_argument("--seed", type=int, default=42)
    parser.add_argument("--max-length", type=int, default=1024)
    parser.add_argument("--max-steps", type=int, default=100)
    args = parser.parse_args()
    if args.max_steps < 1 or args.max_length < 64:
        parser.error("max steps must be positive and max length at least 64")
    if args.output.exists():
        parser.error("output already exists; choose a new run directory")
    raw = args.dataset.read_bytes()
    rows = select_train_rows(raw)
    import torch
    from peft import LoraConfig, get_peft_model, prepare_model_for_kbit_training
    from transformers import AutoModelForCausalLM, AutoTokenizer, BitsAndBytesConfig, set_seed

    if not torch.cuda.is_available():
        parser.error("select a CUDA GPU runtime in Colab")
    set_seed(args.seed)
    tokenizer = AutoTokenizer.from_pretrained(BASE_MODEL, revision=BASE_REVISION)
    encoded = [x for row in rows if (x := encode(row, tokenizer, args.max_length)) is not None]
    if len(encoded) < 16:
        parser.error("fewer than 16 untruncated training examples; expand the audited trace slice")
    quant = BitsAndBytesConfig(load_in_4bit=True, bnb_4bit_quant_type="nf4",
                               bnb_4bit_use_double_quant=True, bnb_4bit_compute_dtype=torch.float16)
    base = AutoModelForCausalLM.from_pretrained(BASE_MODEL, revision=BASE_REVISION,
                                               quantization_config=quant, device_map={"": 0},
                                               torch_dtype=torch.float16)
    base.config.use_cache = False
    model = get_peft_model(prepare_model_for_kbit_training(base),
                           LoraConfig(r=16, lora_alpha=32, lora_dropout=0.05,
                                      target_modules="all-linear", task_type="CAUSAL_LM"))
    model.train()
    optimizer = torch.optim.AdamW((p for p in model.parameters() if p.requires_grad), lr=1e-4)
    rng = random.Random(args.seed)
    grad_accumulation = min(8, len(encoded))
    losses = []
    for step in range(args.max_steps):
        optimizer.zero_grad(set_to_none=True)
        total = 0.0
        for example in rng.sample(encoded, grad_accumulation):
            inputs = {k: torch.tensor([v], device="cuda", dtype=torch.long) for k, v in example.items()}
            loss = model(**inputs).loss
            if not torch.isfinite(loss).item():
                raise RuntimeError("non-finite loss; no adapter saved")
            (loss / grad_accumulation).backward()
            total += loss.item()
        torch.nn.utils.clip_grad_norm_(model.parameters(), max_norm=1.0, error_if_nonfinite=True)
        optimizer.step()
        losses.append(total / grad_accumulation)
        if (step + 1) % 10 == 0:
            print(f"step={step + 1} loss={losses[-1]:.4f}", flush=True)
    model.save_pretrained(args.output, safe_serialization=True)
    tokenizer.save_pretrained(args.output)
    meta = {"base_model": BASE_MODEL, "base_revision": BASE_REVISION, "source_revision": SOURCE_REV,
            "dataset_sha256": hashlib.sha256(raw).hexdigest(), "train_examples": len(encoded),
            "over_length": len(rows) - len(encoded), "seed": args.seed, "steps": args.max_steps,
            "max_length": args.max_length, "gpu": torch.cuda.get_device_name(0), "train_loss": losses,
            "gradient_accumulation": grad_accumulation, "learning_rate": 1e-4, "lora_rank": 16}
    (args.output / "run.json").write_text(json.dumps(meta, indent=2) + "\n")


if __name__ == "__main__":
    main()

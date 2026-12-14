"""Compare frozen model choices with uniform, fixed-order and oracle baselines."""
import argparse
from contextlib import nullcontext
import hashlib
import json
from pathlib import Path
import random

from infer_frozen import ADAPTER_REV, BASE_REV, hash_file
from typed_choices import write

DIGESTS = (
    "535485b26038ac24f4e8a86e1a73ed417d8992e3192f6305b7fcc4fb92efa210",
    "4135a5176bd02e75d1e20167113bc25962bdfee5a44aa3fc270af6c905b1d441",
)
LABELS = "ABCD"


def prompts(rows, arms):
    for row in rows:
        for arm in arms:
            options = row[arm]
            if len(options) == 1:
                continue  # exact forced-choice outcome, no model forward required
            # Every option appears exactly once at every position.
            for rotation in range(len(options)):
                order = list(range(rotation, len(options))) + list(range(rotation))
                menu = "\n".join(f"{LABELS[j]}. {options[k]['tactic']}" for j, k in enumerate(order))
                prompt = (
                    "Select the Lean tactic most likely to close the goal. "
                    "If none closes it, prefer a tactic that makes progress. "
                    "Reply with the letter only.\n\n"
                    + row["state"] + "\n\n" + menu + "\nAnswer:"
                )
                yield dict(id=row["id"], arm=arm, order=order, prompt=prompt)


def summarize(rows, arms, scores):
    by_key = {(r["id"], arm): r[arm] for r in rows for arm in arms}
    by_model = {}
    for receipt in scores:
        key = receipt["id"], receipt["arm"], receipt["model"]
        by_model.setdefault(key, []).append(
            receipt["order"][max(range(len(receipt["logits"])), key=receipt["logits"].__getitem__)]
        )
    ans = {}
    for arm in arms:
        per_row = []
        for row in rows:
            key = row["id"], arm
            options = by_key[key]
            close = [x["label"] == "closed" for x in options]
            advance = [x["label"] in {"closed", "progressed"} for x in options]
            rates = {
                "first": (int(close[0]), int(advance[0])),
                "uniform": (sum(close)/len(close), sum(advance)/len(advance)),
                "oracle": (int(any(close)), int(any(advance))),
            }
            for model in ("base", "adapter"):
                indices = by_model.get((*key, model), [0] if len(options) == 1 else [])
                if len(indices) != len(options):
                    raise ValueError(("incomplete rotations", key, model))
                rates[model] = (sum(close[i] for i in indices)/len(indices),
                                sum(advance[i] for i in indices)/len(indices))
            per_row.append((row["family"], rates))

        def aggregate(data):
            return {name: {
                "closes": round(sum(rates[name][0] for _, rates in data), 6),
                "advances_or_closes": round(sum(rates[name][1] for _, rates in data), 6),
            } for name in ("first", "uniform", "oracle", "base", "adapter")}

        delta = [rates["adapter"][0] - rates["base"][0] for _, rates in per_row]
        rng = random.Random(0)
        draws = sorted(sum(rng.choices(delta, k=len(delta)))/len(delta) for _ in range(10000))
        ans[arm] = dict(goals=len(rows), results=aggregate(per_row),
                        delta_close_pp=round(100*sum(delta)/len(delta), 3),
                        paired_goal_bootstrap_close_pp=[round(100*draws[i], 3) for i in (249,9749)],
                        by_family={f: aggregate([p for p in per_row if p[0] == f])
                                   for f in sorted({f for f, _ in per_row})})
    return ans


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("choices", "base", "adapter", "out"):
        p.add_argument("--" + name, type=Path, required=True)
    p.add_argument("--arm", action="append", choices=("shortlist", "augmented"), required=True)
    p.add_argument("--batch", type=int, default=8)
    a = p.parse_args()
    a.out.mkdir(parents=True, exist_ok=True)
    import peft
    import torch
    import transformers
    from accelerate import init_empty_weights
    from safetensors.torch import load_file
    from transformers import AutoConfig, AutoModelForCausalLM, AutoTokenizer

    torch.set_num_threads(4)
    torch.set_num_interop_threads(1)
    model_path = a.base / "model.safetensors"
    adapter_path = a.adapter / "adapter_model.safetensors"
    if (hash_file(model_path), hash_file(adapter_path)) != DIGESTS:
        raise ValueError("unexpected weights")
    tok = AutoTokenizer.from_pretrained(a.base, local_files_only=True)
    tok.padding_side, tok.pad_token = "left", tok.eos_token
    cfg = AutoConfig.from_pretrained(a.base, local_files_only=True)
    with init_empty_weights():
        base = AutoModelForCausalLM.from_config(cfg, torch_dtype=torch.bfloat16)
    missing, unexpected = base.load_state_dict(load_file(model_path), assign=True, strict=False)
    if unexpected or set(missing)-{"lm_head.weight"}:
        raise RuntimeError((missing, unexpected))
    base.tie_weights()
    if any(p.is_meta for p in base.parameters()):
        raise RuntimeError("incomplete model")
    model = peft.PeftModel.from_pretrained(
        base, a.adapter, is_trainable=False, local_files_only=True, autocast_adapter_dtype=False
    ).eval()
    if any(p.requires_grad for p in model.parameters()):
        raise RuntimeError("weights are not frozen")

    raw = a.choices.read_bytes()
    rows = json.loads(raw)
    variants = list(prompts(rows, a.arm))
    suffixes = [tok.encode(" " + label, add_special_tokens=False) for label in LABELS]
    if any(len(s) != 1 for s in suffixes) or len({s[0] for s in suffixes}) != len(suffixes):
        raise ValueError("choice labels must be distinct single tokens")
    for v in variants:
        encoded = tok.encode(v["prompt"], add_special_tokens=False)
        for label, suffix in zip(LABELS, suffixes, strict=True):
            if tok.encode(v["prompt"] + " " + label, add_special_tokens=False) != encoded + suffix:
                raise ValueError("label token crosses prompt boundary")

    scores = []
    checkpoint = a.out / "logits.partial.json"
    contract = dict(choices_sha256=hashlib.sha256(raw).hexdigest(),
                    arms=a.arm, batch=a.batch, checkpoints=list(DIGESTS),
                    torch=str(torch.__version__), peft=peft.__version__,
                    transformers=transformers.__version__)
    if checkpoint.exists():
        progress = json.loads(checkpoint.read_text())
        if progress["contract"] != contract or progress["offset"] not in range(0, len(variants)+a.batch, a.batch):
            if not (progress["contract"] == contract and progress["offset"] == len(variants)):
                raise ValueError("mismatched rank checkpoint")
        scores = progress["scores"]
        offset = progress["offset"]
        if offset > len(variants) or len(scores) != 2*offset:
            raise ValueError("incomplete rank checkpoint")
    else:
        offset = 0
    with torch.inference_mode():
        for start in range(offset, len(variants), a.batch):
            part = variants[start:start+a.batch]
            x = tok([r["prompt"] for r in part], padding=True, return_tensors="pt", add_special_tokens=False)
            for name in ("base", "adapter"):
                with model.disable_adapter() if name == "base" else nullcontext():
                    logits = model(**x, use_cache=False, logits_to_keep=1).logits[:, -1, [s[0] for s in suffixes]]
                for v, values in zip(part, logits.float().tolist(), strict=True):
                    scores.append(v | dict(model=name, logits=values[:len(v["order"])]))
            tmp = checkpoint.with_suffix(".tmp")
            write(tmp, dict(contract=contract,offset=start+len(part),scores=scores))
            tmp.replace(checkpoint)
            print(start+len(part), "/", len(variants), flush=True)
    metadata = dict(base_rev=BASE_REV, adapter_rev=ADAPTER_REV, checkpoint_sha256=DIGESTS,
                    choices_sha256=hashlib.sha256(raw).hexdigest(), arms=a.arm,
                    torch=str(torch.__version__), peft=peft.__version__, transformers=transformers.__version__,
                    dtype="bfloat16", device="cpu", batch=a.batch, token_ids=[s[0] for s in suffixes])
    # Prompt text is reproducible from checked choices and the logged order.
    write(a.out / "logits.json", dict(metadata=metadata, scores=[{k:v for k,v in r.items() if k!="prompt"} for r in scores]))
    result = summarize(rows, a.arm, scores)
    write(a.out / "ranking.json", result)
    print(json.dumps(result), flush=True)


if __name__ == "__main__":
    main()

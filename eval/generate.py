"""Matched inference on frozen prompts. No generation is executed here."""
import argparse
import hashlib
import json
from pathlib import Path

from transformers import AutoModelForCausalLM, AutoTokenizer, BitsAndBytesConfig, set_seed
from peft import PeftModel
from contextlib import nullcontext
import torch

BASE = "Qwen/Qwen2.5-Coder-1.5B"
BASE_REV = "df3ce67c0e24480f20468b6ef2894622d69eb73b"
ADAPTER = "NewSonnet/ZetaReplay-Lean-1.5B"
ADAPTER_REV = "48679d2f79cead6bb205d1ad1353060295865d38"
SEEDS = (0, 1729, 2718)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--root", type=Path, default=Path(__file__).resolve().parent)
    p.add_argument("--output", type=Path, required=True)
    args = p.parse_args()
    assert torch.cuda.is_available(), "Select a free Colab GPU runtime."
    raw = (args.root / "prompts.json").read_bytes()
    goals = json.loads(raw)
    definitions = (args.root / "gridpaths_context.lean").read_text()
    tokenizer = AutoTokenizer.from_pretrained(BASE, revision=BASE_REV, token=False)
    tokenizer.padding_side = "left"
    tokenizer.pad_token = tokenizer.eos_token
    quant = BitsAndBytesConfig(load_in_4bit=True, bnb_4bit_quant_type="nf4",
                               bnb_4bit_use_double_quant=True, bnb_4bit_compute_dtype=torch.float16)
    base = AutoModelForCausalLM.from_pretrained(BASE, revision=BASE_REV, token=False,
                                               quantization_config=quant, device_map={"": 0},
                                               torch_dtype=torch.float16).eval()
    model = PeftModel.from_pretrained(base, ADAPTER, revision=ADAPTER_REV,
                                      token=False, is_trainable=False).eval()
    rows = []
    for tier in ("near", "transfer"):
        subset = [g for g in goals if g["tier"] == tier]
        prefixes = [f"Lean 4 declarations in scope:\n{definitions}\n"
                    f"open ZetaProbe ZetaProbe.Step\n\n{g['prompt']}" for g in subset]
        x = tokenizer(prefixes, padding=True, add_special_tokens=False, return_tensors="pt").to("cuda")
        width = x.input_ids.size(1)
        with torch.inference_mode():
            for seed in SEEDS:
                opts = {"do_sample":bool(seed), "max_new_tokens":96,
                        "eos_token_id":tokenizer.eos_token_id, "pad_token_id":tokenizer.eos_token_id,
                        "temperature":0.7 if seed else None, "top_p":0.95 if seed else None,
                        "top_k":0 if seed else None, "use_cache":True}
                for arm in ("base", "adapter"):
                    set_seed(seed)
                    with (model.disable_adapter() if arm == "base" else nullcontext()):
                        ids = model.generate(**x, **opts)
                    for g, continuation in zip(subset, ids[:,width:]):
                        rows.append({"id":g["id"],"arm":arm,"seed":seed,
                                     "completion":tokenizer.decode(continuation, skip_special_tokens=True)})
                    print(f"{tier} {arm} seed={seed}: {len(subset)} attempts", flush=True)
    args.output.write_text(json.dumps(rows, ensure_ascii=False))
    info = {"base_revision":BASE_REV, "adapter_revision":ADAPTER_REV,
            "gpu":torch.cuda.get_device_name(0), "torch":torch.__version__,
            "prompts_sha256":hashlib.sha256(raw).hexdigest(),
            "context_sha256":hashlib.sha256(definitions.encode()).hexdigest(),
            "generation_sha256":hashlib.sha256(args.output.read_bytes()).hexdigest()}
    args.output.with_suffix(".meta.json").write_text(json.dumps(info, indent=2)+"\n")
    print(json.dumps(info), flush=True)


if __name__ == "__main__":
    main()

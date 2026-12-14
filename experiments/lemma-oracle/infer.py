"""Run matched frozen inference on the pinned Qwen base and ZetaReplay LoRA."""
import argparse
from contextlib import nullcontext
import hashlib
import json
from pathlib import Path
import time
from textwrap import dedent

from check import BASE_REV, ADAPTER_REV, ROOT, dump


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("output", type=Path)
    p.add_argument("--base", help="local snapshot of the pinned base")
    p.add_argument("--adapter", help="local snapshot of the pinned adapter")
    p.add_argument("--prompts", type=Path, default=ROOT / "prompts.json")
    p.add_argument("--stop-at-blank-line", action="store_true",
                   help="source completion only; fixed declaration-boundary stop")
    p.add_argument("--device", choices=["cpu", "cuda"], default="cpu")
    p.add_argument("--threads", type=int, default=6)
    p.add_argument("--batch", type=int, default=12)
    p.add_argument("--tokens", type=int, default=64)
    p.add_argument("--seeds", nargs="+", type=int, default=[0])
    args = p.parse_args()

    import torch
    from transformers import AutoModelForCausalLM, AutoTokenizer, set_seed
    import transformers
    from peft import PeftModel
    import peft

    torch.set_num_threads(args.threads)
    torch.set_num_interop_threads(1)
    b = args.base or "Qwen/Qwen2.5-Coder-1.5B"
    a = args.adapter or "NewSonnet/ZetaReplay-Lean-1.5B"
    base_opts = {"local_files_only": True} if args.base else {"revision": BASE_REV, "token": False}
    adapter_opts = {"local_files_only": True} if args.adapter else {"revision": ADAPTER_REV, "token": False}
    raw = args.prompts.read_bytes()
    prompts = json.loads(raw)
    print("Loading frozen model", flush=True)
    tok = AutoTokenizer.from_pretrained(b, **base_opts)
    tok.padding_side = "left"
    tok.pad_token = tok.eos_token
    base = AutoModelForCausalLM.from_pretrained(
        b, **base_opts, dtype=torch.bfloat16, device_map={"": args.device}, use_safetensors=True)
    model = PeftModel.from_pretrained(base, a, **adapter_opts, is_trainable=False).eval()
    if any(parameter.requires_grad for parameter in model.parameters()):
        raise RuntimeError("expected frozen parameters")

    metadata = {"base_revision": BASE_REV, "adapter_revision": ADAPTER_REV,
                "prompts_sha256": hashlib.sha256(raw).hexdigest(), "dtype": "bfloat16",
                "device": args.device, "threads": args.threads, "batch_size": args.batch,
                "stop_at_blank_line": args.stop_at_blank_line,
                "max_new_tokens": args.tokens, "seeds": args.seeds, "torch": torch.__version__,
                "transformers": transformers.__version__, "peft": peft.__version__}
    rows = []
    with torch.inference_mode():
        for offset in range(0, len(prompts), args.batch):
            sub = prompts[offset:offset + args.batch]
            x = tok([r["prompt"] for r in sub], return_tensors="pt", padding=True,
                    add_special_tokens=False).to(args.device)
            w = x.input_ids.shape[1]
            for seed in args.seeds:
                options = {"do_sample": bool(seed), "max_new_tokens": args.tokens,
                           "temperature": 0.7 if seed else None, "top_p": 0.95 if seed else None,
                           "top_k": 0 if seed else None, "pad_token_id": tok.eos_token_id,
                           "eos_token_id": tok.eos_token_id, "use_cache": True}
                if args.stop_at_blank_line:
                    options.update(stop_strings=["\n\n"], tokenizer=tok)
                for arm in ("base", "adapter"):
                    set_seed(seed)
                    start = time.monotonic()
                    with (model.disable_adapter() if arm == "base" else nullcontext()):
                        y = model.generate(**x, **options)
                    for r, ids in zip(sub, y[:, w:]):
                        decoded = tok.decode(ids, skip_special_tokens=True)
                        if args.stop_at_blank_line:
                            decoded = dedent("  " + decoded.split("\n\n", 1)[0])
                        rows.append({k: r[k] for k in ("id", "family", "arm")} |
                                    {"model": arm, "seed": seed,
                                     "completion": decoded})
                    print(f"{offset:02d} {arm} seed={seed}: {len(sub)} in {time.monotonic()-start:.1f}s", flush=True)
                    dump(args.output.with_suffix(".partial.json"), {"metadata": metadata, "rows": rows})
    dump(args.output, {"metadata": metadata, "rows": rows})


if __name__ == "__main__":
    main()

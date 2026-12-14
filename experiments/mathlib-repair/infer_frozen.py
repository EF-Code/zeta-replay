"""Run compute-matched frozen Qwen base and ZetaReplay adapter on cohort prompts."""
import argparse
from contextlib import nullcontext
import hashlib
import json
from pathlib import Path
import time

BASE_REV="df3ce67c0e24480f20468b6ef2894622d69eb73b"
ADAPTER_REV="48679d2f79cead6bb205d1ad1353060295865d38"

def hash_file(path):
    with open(path,"rb") as stream:
        return hashlib.file_digest(stream,"sha256").hexdigest()

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--prompts",type=Path,required=True)
    p.add_argument("--base",type=Path,required=True)
    p.add_argument("--adapter",type=Path,required=True)
    p.add_argument("--out",type=Path,required=True)
    p.add_argument("--batch",type=int,default=8)
    p.add_argument("--device",choices=("cpu","cuda"),default="cpu")
    a=p.parse_args()
    import torch, transformers, peft
    from transformers import AutoConfig,AutoModelForCausalLM,AutoTokenizer
    from peft import PeftModel
    torch.set_num_threads(6)
    torch.set_num_interop_threads(1)
    torch.manual_seed(0)
    raw=a.prompts.read_bytes()
    prompts=json.loads(raw)
    tok=AutoTokenizer.from_pretrained(a.base,local_files_only=True)
    tok.padding_side="left"
    tok.pad_token=tok.eos_token
    if a.device=="cpu":
        # Assign file-backed safetensors instead of allocating a second full copy.
        from accelerate import init_empty_weights
        from safetensors.torch import load_file
        cfg=AutoConfig.from_pretrained(a.base,local_files_only=True)
        with init_empty_weights():
            base=AutoModelForCausalLM.from_config(cfg,torch_dtype=torch.bfloat16)
        missing,unexpected=base.load_state_dict(load_file(a.base/"model.safetensors"),assign=True,strict=False)
        if unexpected or set(missing)-{"lm_head.weight"}:
            raise RuntimeError((missing,unexpected))
        base.tie_weights()
        if any(v.is_meta for v in base.parameters()):
            raise RuntimeError("incomplete file-backed model")
    else:
        base=AutoModelForCausalLM.from_pretrained(a.base,local_files_only=True,
                torch_dtype=torch.bfloat16,device_map={"":a.device},use_safetensors=True)
    model=PeftModel.from_pretrained(base,a.adapter,is_trainable=False,local_files_only=True,autocast_adapter_dtype=False).eval()
    if any(v.requires_grad for v in model.parameters()):
        raise RuntimeError("weight freeze failed")
    meta=dict(base_revision=BASE_REV,adapter_revision=ADAPTER_REV,
              base_weights_sha256=hash_file(a.base/"model.safetensors"),
              adapter_weights_sha256=hash_file(a.adapter/"adapter_model.safetensors"),
              prompts_sha256=hashlib.sha256(raw).hexdigest(),device=a.device,dtype="bfloat16",
              seeds=[0],attempts_per_model=1,batch=a.batch,max_new_tokens=32,
              torch=str(torch.__version__),transformers=transformers.__version__,peft=peft.__version__)
    rows=[]
    with torch.inference_mode():
        for start in range(0,len(prompts),a.batch):
            part=prompts[start:start+a.batch]
            x=tok([r["prompt"] for r in part],padding=True,return_tensors="pt",add_special_tokens=False).to(a.device)
            for name in ("base","adapter"):
                t0=time.monotonic()
                with model.disable_adapter() if name=="base" else nullcontext():
                    seq=model.generate(**x,do_sample=False,max_new_tokens=32,pad_token_id=tok.pad_token_id)
                for r,y in zip(part,seq[:,x.input_ids.shape[1]:],strict=True):
                    rows.append({k:r[k] for k in ("id","family","arm")}|
                                dict(model=name,seed=0,completion=tok.decode(y,skip_special_tokens=True)))
                print(start,name,len(part),round(time.monotonic()-t0,2),flush=True)
                tmp=a.out.with_suffix(".partial.json")
                tmp.write_text(json.dumps({"metadata":meta,"rows":rows},ensure_ascii=False,indent=2)+"\n")
    assert len(rows)==2*len(prompts)
    tmp.replace(a.out)

if __name__=="__main__":
    main()

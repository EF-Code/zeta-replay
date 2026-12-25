"""Frozen adapter vs base on verifier-graded held-out finite menus.
No training, no execution of model-generated text.
"""
from __future__ import annotations
import collections, hashlib, json, math, random, re, time
from pathlib import Path
BASE="Qwen/Qwen2.5-Coder-1.5B"
BASE_REV="df3ce67c0e24480f20468b6ef2894622d69eb73b"
ADAPTER="NewSonnet/ZetaReplay-Qwen2.5-Coder-1.5B-RL"
ADAPTER_REV="731b8ec982585adc4f5c8573eb7e5e38263017f9"
TABLE_SHA="693b26bcfe23702fa3e958741ec321abec7495d775a1c1aa63148386845d3fad"
LABELS="ABCD"
REPEATS=4

def permutations(name,index):
    raw=hashlib.sha256(f"heldout-v1:{name}:{index}".encode()).digest()
    p=list(range(4));random.Random(int.from_bytes(raw[:8],"big")).shuffle(p)
    return [p[i:]+p[:i] for i in range(REPEATS)]

def render(state,order):
    lines=["Select one Lean tactic block that advances the proof. Reply with its letter only.",
           "Lean goal:\n"+"\n".join(state["goals"]),"Options:"]
    lines.extend(f"{LABELS[i]}. {state['options'][j]['action']}" for i,j in enumerate(order))
    return "\n".join(lines)+"\nAnswer:"

def validate_table(table):
    assert table["schema"]=="zeta-heldout-finite-v1" and len(table["episodes"])==24
    assert sum(len(e["states"]) for e in table["episodes"])==53
    assert len({e["name"] for e in table["episodes"]})==24
    for e in table["episodes"]:
        for i,s in enumerate(e["states"]):
            assert len(s["options"])==4 and len({o["action"] for o in s["options"]})==4
            assert s["options"][0]["edge"]==("solved" if i+1==len(e["states"]) else "next")
            assert sum(o["edge"] in {"next","solved"} for o in s["options"])==1
            assert all(o["reward"]==int(o["edge"]=="solved") for o in s["options"])

def rows_for(table):
    rows=[]
    for e in table["episodes"]:
        for i,s in enumerate(e["states"]):
            for rep,order in enumerate(permutations(e["name"],i)):
                rows.append({"name":e["name"],"group":e["group"],"state":i,"rep":rep,
                             "order":order,"prompt":render(s,order),"edges":[s["options"][j]["edge"] for j in order],
                             "actions":[s["options"][j]["action"] for j in order],"goals":"\n".join(s["goals"])})
    return rows

def summary(table,rows,choices):
    assert len(choices)==len(rows)
    by={(r["name"],r["state"],r["rep"]):(r,c) for r,c in zip(rows,choices)}
    out=[];state_out=[]
    for r,c in zip(rows,choices):
        assert c in range(4)
        state_out.append({"name":r["name"],"group":r["group"],"state":r["state"],"rep":r["rep"],"choice":c,"edge":r["edges"][c],"correct":r["edges"][c] in {"solved","next"}})
    for e in table["episodes"]:
        for rep in range(REPEATS):
            for i in range(len(e["states"])):
                r,c=by[e["name"],i,rep];edge=r["edges"][c]
                if edge!="next":
                    out.append({"name":e["name"],"group":e["group"],"rep":rep,"reward":int(edge=="solved"),"steps":i+1,"terminal_edge":edge});break
            else:raise ValueError("no terminal outcome")
    by_group={}
    for group in sorted({r["group"] for r in out}):
        ep=[r for r in out if r["group"]==group];st=[r for r in state_out if r["group"]==group]
        by_group[group]={"episodes":len(ep),"solved":sum(x["reward"] for x in ep),"states":len(st),"correct":sum(x["correct"] for x in st)}
    task_scores={e["name"]:sum(x["reward"] for x in out if x["name"]==e["name"]) for e in table["episodes"]}
    return {"solved":sum(r["reward"] for r in out),"episodes":len(out),"state_correct":sum(r["correct"] for r in state_out),"state_decisions":len(state_out),
            "groups":by_group,"tasks_solved_all_four":sum(s==REPEATS for s in task_scores.values()),"tasks_solved_any":sum(s>0 for s in task_scores.values()),
            "per_task":task_scores,"trials":out,"state_trials":state_out}

def heuristics(rows):
    def tokens(x):return set(re.findall(r"[\w']+",x.lower()))
    def overlap(r,j):
        a=tokens(r["actions"][j]);g=tokens(r["goals"])
        return len(a & g)/max(1,len(a))
    return {"first":[0]*len(rows),
            "shortest":[min(range(4),key=lambda i:len(r["actions"][i])) for r in rows],
            "longest":[max(range(4),key=lambda i:len(r["actions"][i])) for r in rows],
            "lexical_overlap":[max(range(4),key=lambda i:overlap(r,i)) for r in rows]}

def run(table,output,batch_size=8):
    validate_table(table);rows=rows_for(table)
    import torch
    from transformers import AutoTokenizer,AutoModelForCausalLM
    from peft import PeftModel
    from contextlib import nullcontext
    from huggingface_hub import hf_hub_download
    checkpoint=Path(hf_hub_download(ADAPTER,"adapter_model.safetensors",revision=ADAPTER_REV,token=False))
    assert hashlib.sha256(checkpoint.read_bytes()).hexdigest()=="87363aeaf1c411e23f36d571878d445c365be062f2b841ec2e752bb212630eef"
    assert torch.cuda.is_available(),"GPU required for this timed run"
    tok=AutoTokenizer.from_pretrained(BASE,revision=BASE_REV,token=False,trust_remote_code=False)
    tok.padding_side="left"
    if tok.pad_token_id is None: tok.pad_token=tok.eos_token
    ids=[tok.encode(c,add_special_tokens=False) for c in LABELS];assert all(len(x)==1 for x in ids)
    ids=[x[0] for x in ids]
    base=AutoModelForCausalLM.from_pretrained(BASE,revision=BASE_REV,token=False,torch_dtype=torch.float16,trust_remote_code=False).to("cuda")
    policy=PeftModel.from_pretrained(base,ADAPTER,revision=ADAPTER_REV,token=False).eval()
    assert not any(p.requires_grad for p in policy.parameters())
    out={"scope":"held-out from adapter training; authored finite menu diagnostic only","table_sha256":TABLE_SHA,
         "adapter_revision":ADAPTER_REV,"base_revision":BASE_REV,"gpu":torch.cuda.get_device_name(0),
         "repeat_count":REPEATS,"uniform_expected_solved":REPEATS*sum(4**(-len(e["states"])) for e in table["episodes"]),"policies":{}}
    for name,choices in heuristics(rows).items():out["policies"][name]=summary(table,rows,choices)
    for name in ("base","adapter"):
        t=time.time();choices=[]
        with (policy.disable_adapter() if name=="base" else nullcontext()),torch.inference_mode():
            for i in range(0,len(rows),batch_size):
                batch=rows[i:i+batch_size]
                x=tok([r["prompt"] for r in batch],add_special_tokens=False,padding=True,return_tensors="pt").to("cuda")
                if x.input_ids.shape[1]>2048:raise ValueError("prompt too long")
                scores=policy(**x,logits_to_keep=1,use_cache=False).logits[:,-1,ids].float()
                assert torch.isfinite(scores).all()
                choices.extend(scores.argmax(-1).tolist())
                if i%64==0: print(name, f"{len(choices)}/{len(rows)} decisions",flush=True)
        out["policies"][name]=summary(table,rows,choices)
        out["policies"][name]["seconds"]=time.time()-t
        print(name,{k:out["policies"][name][k] for k in ("solved","episodes","state_correct","state_decisions","tasks_solved_all_four")},flush=True)
    base_trials=out["policies"]["base"]["trials"];adapt_trials=out["policies"]["adapter"]["trials"]
    assert all((a["name"],a["rep"])==(b["name"],b["rep"]) for a,b in zip(base_trials,adapt_trials))
    out["paired_episode_gains"]=sum(a["reward"]<b["reward"] for a,b in zip(base_trials,adapt_trials))
    out["paired_episode_losses"]=sum(a["reward"]>b["reward"] for a,b in zip(base_trials,adapt_trials))
    out["software"]={"torch":torch.__version__}
    output.parent.mkdir(parents=True,exist_ok=True)
    output.write_text(json.dumps(out,indent=2)+"\n")
    print("Result saved",output,flush=True)
    return out

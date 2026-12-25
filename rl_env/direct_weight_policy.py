"""Direct full-matrix weight updates vs rank-8 LoRA on the finite Lean replay pilot.

No model-generated tactics are executed. This is a limited selection experiment.
The original training table and previously observed held-out diagnostic are fixed;
the latter is a reused diagnostic, not a fresh confirmatory test.
"""
from __future__ import annotations
from pathlib import Path
import contextlib, gc, hashlib, json, random, time, math, collections
from .heldout_policy import BASE, BASE_REV, ADAPTER, ADAPTER_REV, rows_for, summary, render, validate_table

TRAIN_SHA="38ee1c25a4b9d056a522452adb08db3d71da7f890ccd1b2cb386b2271be62828"
HELD_SHA="693b26bcfe23702fa3e958741ec321abec7495d775a1c1aa63148386845d3fad"
ADAPTER_SHA="87363aeaf1c411e23f36d571878d445c365be062f2b841ec2e752bb212630eef"
ARMS=(("matched_lora",5e-5),("direct_5e-6",5e-6),("direct_5e-5",5e-5))
SEED=42
EPISODES=40

def sha(data):return hashlib.sha256(data).hexdigest()
def seed_of(*fields):return int.from_bytes(hashlib.sha256(":".join(map(str,fields)).encode()).digest()[:8],"big")
def schedule(table):
    tasks=list(range(len(table["episodes"])));out=[]
    for epoch in range(2):
        perm=tasks.copy();random.Random(seed_of("task",SEED,epoch)).shuffle(perm);out+=perm
    return out
def menu_order(episode,state):
    order=list(range(4));random.Random(seed_of("menu",SEED,episode,state)).shuffle(order);return order

def check_tables(train,held):
    assert train["schema"]=="zeta-verified-finite-replay-v1" and len(train["episodes"])==20
    assert sum(len(e["states"]) for e in train["episodes"])==42
    assert all(len(s["options"])==4 for e in train["episodes"] for s in e["states"])
    assert all(e["group"]=="rh-gridpaths-train-only" for e in train["episodes"])
    validate_table(held)
    assert not ({e["name"] for e in train["episodes"]}&{e["name"] for e in held["episodes"]})

def load_tables(train_path,held_path):
    raw=Path(train_path).read_bytes();assert sha(raw)==TRAIN_SHA
    other=Path(held_path).read_bytes();assert sha(other)==HELD_SHA
    train,held=json.loads(raw),json.loads(other);check_tables(train,held)
    return train,held

def run(train,held,outdir,batch_size=8):
    import torch
    from transformers import AutoModelForCausalLM,AutoTokenizer
    from peft import PeftModel,LoraConfig,get_peft_model
    from huggingface_hub import hf_hub_download
    from safetensors.torch import save_file,load_file
    assert torch.cuda.is_available()
    check_tables(train,held)
    outdir=Path(outdir)
    outdir.mkdir(parents=True,exist_ok=False)
    torch.manual_seed(SEED);torch.cuda.manual_seed_all(SEED)
    tok=AutoTokenizer.from_pretrained(BASE,revision=BASE_REV,token=False,trust_remote_code=False)
    tok.padding_side="left"
    if tok.pad_token_id is None:tok.pad_token=tok.eos_token
    ids=[tok.encode(x,add_special_tokens=False) for x in "ABCD"]
    assert all(len(x)==1 for x in ids);ids=[x[0] for x in ids]
    assert len(set(ids))==4
    def get_base():
        m=AutoModelForCausalLM.from_pretrained(BASE,revision=BASE_REV,token=False,torch_dtype=torch.float16,trust_remote_code=False).to("cuda")
        m.config.use_cache=False
        m.eval()
        for p in m.parameters():p.requires_grad_(False)
        return m
    def logits(m,prompts,amp=False):
        batch=tok(prompts,add_special_tokens=False,padding=True,return_tensors="pt").to("cuda")
        if batch.input_ids.shape[1]>2048:raise ValueError("prompt length cap")
        with (torch.autocast("cuda",dtype=torch.float16) if amp else contextlib.nullcontext()):
            return m(**batch,use_cache=False,logits_to_keep=1).logits[:,-1,ids].float()
    tables={"train":train,"reused_heldout":held}
    rowsets={name:rows_for(t) for name,t in tables.items()}
    def score(m,amp=False):
        out={};overall_logits=[]
        for key,rows in rowsets.items():
            start=time.time();choices=[];ls=[]
            with torch.inference_mode():
                for i in range(0,len(rows),batch_size):
                    z=logits(m,[r["prompt"] for r in rows[i:i+batch_size]],amp)
                    assert torch.isfinite(z).all()
                    choices.extend(z.argmax(-1).tolist());ls.append(z.cpu())
            s=summary(tables[key],rows,choices)
            out[key]={"solved":s["solved"],"episodes":s["episodes"],"state_correct":s["state_correct"],"state_decisions":s["state_decisions"],
                      "all_rotations":s["tasks_solved_all_four"],"groups":s["groups"],"choices":"".join(map(str,choices)),"seconds":time.time()-start}
            overall_logits.append(torch.cat(ls))
        return out,torch.cat(overall_logits)
    def emit(name,row):print(name,{k:{x:v[x] for x in ("solved","episodes","state_correct","state_decisions","all_rotations")} for k,v in row.items()},flush=True)
    def release(m):
        del m
        gc.collect();torch.cuda.empty_cache()
    def record():
        (outdir/"report.json").write_text(json.dumps(report,indent=2)+"\n")
    report={"scope":"Direct q/v matrix updates; reused diagnostic, not fresh external proof benchmark",
            "base_revision":BASE_REV,"published_adapter_revision":ADAPTER_REV,"train_table_sha256":TRAIN_SHA,"heldout_table_sha256":HELD_SHA,
            "gpu":torch.cuda.get_device_name(0),"software":{"torch":torch.__version__},"seed":SEED,"episodes_per_arm":EPISODES,
            "arms":{}}
    # Verify released adapter before using it; no credentials.
    file=Path(hf_hub_download(ADAPTER,"adapter_model.safetensors",revision=ADAPTER_REV,token=False));assert sha(file.read_bytes())==ADAPTER_SHA
    m=get_base()
    m0=getattr(m,"model",None)
    frozen_scores,base_logits=score(m);report["arms"]["frozen"]={"scores":frozen_scores};emit("frozen",frozen_scores)
    m_lora=PeftModel.from_pretrained(m,ADAPTER,revision=ADAPTER_REV,token=False).eval()
    lora_scores,lora_logits=score(m_lora);report["arms"]["published_lora"]={"scores":lora_scores};emit("published_lora",lora_scores)
    merged=m_lora.merge_and_unload(safe_merge=True).eval()
    merged_scores,merged_logits=score(merged);report["arms"]["merged_lora"]={"scores":merged_scores};emit("merged_lora",merged_scores)
    report["merge_max_logit_delta"]=float((merged_logits-lora_logits).abs().max())
    report["merge_argmax_agreement"]=int((merged_logits.argmax(-1)==lora_logits.argmax(-1)).sum())
    report["merge_decisions"]=int(lora_logits.shape[0])
    print("merge logit max",report["merge_max_logit_delta"],"argmax",report["merge_argmax_agreement"],"/",report["merge_decisions"],flush=True)
    assert not any("lora_" in k for k,_ in merged.named_parameters())
    del merged,m_lora,m,m0
    gc.collect();torch.cuda.empty_cache();record()
    # All training arms see the identical task schedule and deterministic state menus.
    def train_arm(m,name,lr,params,amp):
        optimiser=torch.optim.AdamW(params,lr=lr,weight_decay=0.0)
        baseline=.25;history=[]
        start=time.time()
        for n,idx in enumerate(schedule(train)):
            task=train["episodes"][idx];trajectory=[]
            for i,state in enumerate(task["states"]):
                order=menu_order(n,i);prompt=render(state,order)
                with torch.no_grad():
                    z=logits(m,[prompt],amp)[0]
                    assert torch.isfinite(z).all()
                    gen=torch.Generator(device="cuda").manual_seed(seed_of("sample",SEED,n,i))
                    choice=int(torch.multinomial(z.softmax(-1),1,generator=gen).item())
                edge=state["options"][order[choice]]["edge"]
                trajectory.append((prompt,choice,edge))
                if edge!="next":break
            reward=int(trajectory[-1][2]=="solved")
            optimiser.zero_grad(set_to_none=True)
            total_loss=0
            for prompt,choice,_ in trajectory:
                z=logits(m,[prompt],amp)[0]
                dist=torch.distributions.Categorical(logits=z)
                loss=(-(reward-baseline)*dist.log_prob(torch.tensor(choice,device="cuda"))-.01*dist.entropy())/len(trajectory)
                assert bool(torch.isfinite(loss))
                loss.backward();total_loss+=float(loss.detach())
            norm=torch.nn.utils.clip_grad_norm_(params,1.0,error_if_nonfinite=True)
            optimiser.step();baseline=.9*baseline+.1*reward
            history.append({"episode":n+1,"reward":reward,"steps":len(trajectory),"loss":total_loss,"grad_norm":float(norm)})
            if (n+1)%10==0: print(name,n+1,"/",EPISODES,"sampled successes",sum(x["reward"] for x in history),flush=True)
        result={"seconds":time.time()-start,"sampled_successes":sum(x["reward"] for x in history),"trainable_parameters":sum(x.numel() for x in params),"history":history}
        del optimiser
        for p in params:p.grad=None
        return result
    def frozen_digest(model,target_names):
        # Digest exact bytes of all non-target tensors, without reading any secrets.
        h=hashlib.sha256()
        for k,p in model.named_parameters():
            if k in target_names:continue
            h.update(k.encode());h.update(p.detach().cpu().contiguous().numpy().tobytes())
        return h.hexdigest()
    def targets(model):
        return {k:p for k,p in model.named_parameters() if k.endswith((".q_proj.weight",".v_proj.weight"))}
    for name,lr in ARMS:
        torch.manual_seed(SEED);torch.cuda.manual_seed_all(SEED)
        m=get_base()
        if name=="matched_lora":
            m=get_peft_model(m,LoraConfig(r=8,lora_alpha=16,lora_dropout=0.0,target_modules=["q_proj","v_proj"],task_type="CAUSAL_LM")).eval()
            for p in m.parameters():
                if p.requires_grad:p.data=p.data.float()
            params=[p for p in m.parameters() if p.requires_grad]
            training=train_arm(m,name,lr,params,False)
            scores,_=score(m);report["arms"][name]={"learning_rate":lr,"training":training,"scores":scores}
            emit(name,scores)
            m.save_pretrained(outdir/name,safe_serialization=True)
        else:
            selected=targets(m);assert len(selected)==56
            target_names=set(selected);assert not any("lora_" in k for k,_ in m.named_parameters())
            before={k:p.detach().cpu().clone() for k,p in selected.items()}
            untouched=frozen_digest(m,target_names)
            for p in selected.values():p.data=p.data.float();p.requires_grad_(True)
            params=list(selected.values());assert sum(p.numel() for p in params)>1_089_536
            assert {k for k,p in m.named_parameters() if p.requires_grad}==target_names
            training=train_arm(m,name,lr,params,True)
            # Materialize the trained matrices directly in the model's native dtype.
            for p in params:p.data=p.data.half();p.requires_grad_(False)
            assert frozen_digest(m,target_names)==untouched
            saved={k:p.detach().cpu().contiguous().clone() for k,p in selected.items()}
            change_count=0;norms=[]
            for k,x in saved.items():
                delta=x.float()-before[k].float();change_count+=int(torch.count_nonzero(delta))
                norms.append(float(torch.linalg.vector_norm(delta)/torch.linalg.vector_norm(before[k].float()).clamp_min(1e-30)))
            assert change_count>0
            p=outdir/f"{name}.safetensors";save_file(saved,str(p),metadata={"format":"pt","base_revision":BASE_REV,"scope":"native q/v weight replacements, no LoRA"})
            reloaded=load_file(str(p));assert set(reloaded)==target_names and all(torch.equal(reloaded[k],v) for k,v in saved.items())
            scores,_=score(m);emit(name,scores)
            report["arms"][name]={"learning_rate":lr,"training":training,"scores":scores,"weights":{"parameters":sum(x.numel() for x in saved.values()),"matrices":len(saved),
                "changed_fp16_values":change_count,"median_relative_l2":float(torch.tensor(norms).median()),"frozen_digest_unchanged":True,"checkpoint_bytes":p.stat().st_size,"checkpoint_sha256":sha(p.read_bytes()),"native_matrix_replacements_verified":True}}
            del reloaded,saved,before,selected
        record();del params,m;gc.collect();torch.cuda.empty_cache()
    print("Completed",outdir,flush=True)
    return report

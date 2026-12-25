"""Colab GPU pilot: finite-action REINFORCE on Lean-certified replay edges.

This is a bounded training-only selection experiment, not open proof generation.
No sampled model output is executed, and no unverified edge is rewarded.
"""
from __future__ import annotations
import hashlib, json, random, time
from pathlib import Path

BASE="Qwen/Qwen2.5-Coder-1.5B"
REV="df3ce67c0e24480f20468b6ef2894622d69eb73b"
LABELS="ABCD"

def check_table(table):
    assert table["schema"]=="zeta-verified-finite-replay-v1"
    assert len(table["episodes"])==20
    assert sum(len(e["states"]) for e in table["episodes"])==42
    for e in table["episodes"]:
        assert e["group"]=="rh-gridpaths-train-only"
        assert all(2<=len(s["options"])<=4 for s in e["states"])
        for i,s in enumerate(e["states"]):
            assert any(o["edge"]==("next" if i+1<len(e["states"]) else "solved") for o in s["options"])
            for o in s["options"]:
                assert o["edge"] in {"solved","next","uncovered","rejected"}
                assert o["reward"]==int(o["edge"]=="solved")

def render(state,order):
    parts=["Select one Lean tactic block that advances the proof. Reply with its letter only.", "Lean goal:\n"+"\n".join(state["goals"]),"Options:"]
    parts += [f"{LABELS[i]}. {state['options'][j]['action']}" for i,j in enumerate(order)]
    return "\n".join(parts)+"\nAnswer:"

def run(table,output:Path,episodes=40,seed=42):
    check_table(table)
    if output.exists():raise ValueError("choose a new output folder")
    output.mkdir(parents=True)
    import torch
    from transformers import AutoModelForCausalLM, AutoTokenizer
    from peft import LoraConfig,get_peft_model
    if not torch.cuda.is_available():raise RuntimeError("Select a GPU runtime")
    random.seed(seed);torch.manual_seed(seed);torch.cuda.manual_seed_all(seed)
    tokenizer=AutoTokenizer.from_pretrained(BASE,revision=REV,trust_remote_code=False)
    ids=[tokenizer.encode(letter,add_special_tokens=False) for letter in LABELS]
    assert all(len(x)==1 for x in ids) and len({x[0] for x in ids})==4
    label_ids=[x[0] for x in ids]
    model=AutoModelForCausalLM.from_pretrained(BASE,revision=REV,torch_dtype=torch.float16,trust_remote_code=False).to("cuda")
    model.config.use_cache=False
    model=get_peft_model(model,LoraConfig(r=8,lora_alpha=16,lora_dropout=0.0,target_modules=["q_proj","v_proj"],task_type="CAUSAL_LM"))
    for p in model.parameters():
        if p.requires_grad:p.data=p.data.float()
    model.eval()
    params=[p for p in model.parameters() if p.requires_grad]
    opt=torch.optim.AdamW(params,lr=5e-5)
    def logits(prompt,n):
        tokens=tokenizer(prompt,return_tensors="pt",add_special_tokens=False).input_ids.to("cuda")
        if tokens.shape[1]>2048:raise RuntimeError("Over-length state; never truncate")
        return model(input_ids=tokens).logits[0,-1,label_ids[:n]].float()
    def rollout(episode,rng,greedy):
        trajectory=[]
        for state in episode["states"]:
            order=list(range(len(state["options"])));rng.shuffle(order)
            prompt=render(state,order)
            with torch.no_grad():
                l=logits(prompt,len(order))
                choice=int(l.argmax()) if greedy else int(torch.distributions.Categorical(logits=l).sample())
            edge=state["options"][order[choice]]["edge"]
            trajectory.append((prompt,len(order),choice,edge))
            if edge!="next":return int(edge=="solved"),trajectory
        raise RuntimeError("unterminated replay")
    def evaluation():
        results=[]
        for evaluation_seed in (731,812):
            rng=random.Random(evaluation_seed)
            for task in table["episodes"]:
                reward,trajectory=rollout(task,rng,True)
                results.append({"seed":evaluation_seed,"task":task["name"],"reward":reward,"steps":len(trajectory),"terminal_edge":trajectory[-1][-1]})
        return results
    start=time.time()
    with model.disable_adapter():before=evaluation()
    print("Frozen policy:",sum(x["reward"] for x in before),"/",len(before),flush=True)
    rng=random.Random(seed);baseline=0.25;history=[]
    order=list(range(len(table["episodes"])))
    for i in range(episodes):
        if i%len(order)==0:rng.shuffle(order)
        task=table["episodes"][order[i%len(order)]]
        reward,traj=rollout(task,rng,False)
        opt.zero_grad(set_to_none=True)
        loss_sum=0.0
        for prompt,n,choice,_ in traj:
            distribution=torch.distributions.Categorical(logits=logits(prompt,n))
            loss=(-(reward-baseline)*distribution.log_prob(torch.tensor(choice,device="cuda"))-0.01*distribution.entropy())/len(traj)
            if not torch.isfinite(loss):raise RuntimeError("Non-finite policy loss")
            loss.backward();loss_sum+=float(loss.detach())
        torch.nn.utils.clip_grad_norm_(params,1.0,error_if_nonfinite=True);opt.step()
        baseline=.9*baseline+.1*reward
        history.append({"episode":i+1,"task":task["name"],"reward":reward,"steps":len(traj),"loss":loss_sum,"terminal_edge":traj[-1][-1]})
        if (i+1)%5==0:
            print(f"Episode {i+1}/{episodes}: rewards in last five={sum(x['reward'] for x in history[-5:])}",flush=True)
            (output/"progress.json").write_text(json.dumps(history))
    after=evaluation()
    model.save_pretrained(output/"adapter",safe_serialization=True)
    tokenizer.save_pretrained(output/"adapter")
    report={"scope":"train-only finite candidate table, no generalization claim","base":BASE,"revision":REV,"seed":seed,"episodes":episodes,"table_sha256":hashlib.sha256(json.dumps(table,sort_keys=True).encode()).hexdigest(),"gpu":torch.cuda.get_device_name(0),"seconds":time.time()-start,"before":before,"after":after,"before_solved":sum(x["reward"] for x in before),"after_solved":sum(x["reward"] for x in after),"train":history}
    (output/"run.json").write_text(json.dumps(report,indent=2))
    print("Frozen:",report["before_solved"],"/",len(before),"Trained:",report["after_solved"],"/",len(after),flush=True)
    return report

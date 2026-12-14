"""Export SFT and preference records from the training split only."""
import argparse
from pathlib import Path
import hashlib
import json

INSTRUCTION = (
    "Complete the Lean 4 goal below. Return tactics only, without a code fence. "
    "Your tactic sequence must close all goals. Do not use sorry or admit."
)

def export(data, out):
    manifest=json.loads((data/"manifest.json").read_text())
    src=(data/"train.jsonl").read_bytes()
    if hashlib.sha256(src).hexdigest()!=manifest["file_sha256"]["train.jsonl"]:
        raise ValueError("training digest mismatch")
    rows=list(map(json.loads,src.decode().splitlines()))
    seen={}
    dpo=[]
    for r in rows:
        if r["split"]!="train" or manifest["families"].get(r["group"])!="train":
            raise ValueError("non-training row")
        goal=r["id"].removesuffix("-"+r["failure_type"])
        messages=[{"role":"user","content":INSTRUCTION+"\n\n"+r["prompt"]}]
        choice={"role":"assistant","content":r["chosen"]}
        rival={"role":"assistant","content":r["rejected"]}
        canonical={"messages":messages+[choice]}
        if seen.setdefault(goal,canonical)!=canonical:
            raise ValueError("shared proof state changed within a pair")
        dpo.append({"prompt":messages,"chosen":[choice],"rejected":[rival]})
    if len(rows)!=manifest["preference_pairs"]["train"] or len(seen)!=manifest["proof_states"]["train"]:
        raise ValueError("split count mismatch")
    out.mkdir(parents=True,exist_ok=True)
    for name,items in (("sft",seen.values()),("dpo",dpo)):
        (out/(name+".jsonl")).write_text("".join(json.dumps(r,ensure_ascii=False)+"\n" for r in items),encoding="utf-8")
    print(f"{len(seen)} unique SFT states; {len(dpo)} DPO pairs")
    return len(seen),len(dpo)

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--data",type=Path,default=Path("data"))
    p.add_argument("--out",type=Path,required=True)
    a=p.parse_args()
    export(a.data,a.out)

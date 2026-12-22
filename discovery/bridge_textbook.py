"""Development-only typed application operator induction from prior worked controls.

The same generalized plans are generated for every already studied regression
case. These are NOT independent held-out cases.
"""
import argparse,json,os
from pathlib import Path
from discovery.stateful_textbook import eligible,ROOT,REGRESSION,attempt,dump,sha,NAME

def induce(controls):
    # Learn tactic motifs, not the argument/witness names of reference proofs.
    text="\n".join(controls.values())
    return {
      "rewrite":"rw [" in text,
      "existential_destruct":"obtain ⟨" in text and "refine ⟨" in text,
      "local_witness":"refine ⟨" in text,
      "association":"simp [mul_assoc]" in text,
      "source_sha256":sha(json.dumps(controls,sort_keys=True,ensure_ascii=False)),
    }

def plans(lemma,motifs):
    if not NAME.fullmatch(lemma):raise ValueError("invalid premise")
    i=["intros"];p=[]
    if motifs["local_witness"]:
        for j in range(4):
            p.append(i+[f"zr_local_witness {j}","first | rfl | assumption | simp [mul_assoc]"])
    if motifs["existential_destruct"]:
        p += [i+[f"zr_forward {lemma}","rcases zr_fact with ⟨zr_w, zr_h, zr_unique⟩","refine ⟨zr_w, ?_⟩","intro zr_v","rw [zr_h]","rfl"],
              i+[f"zr_forward {lemma}","rcases zr_fact with ⟨zr_w, zr_h, zr_unique⟩","refine ⟨zr_w, ?_⟩","intro zr_v","first | simpa using DFunLike.congr_fun zr_h zr_v | simpa using congrFun zr_h zr_v"]]
    if motifs["rewrite"]:
        for h in (lemma,"← "+lemma):
            p.append(i+[f"rw [{h}]","first | assumption | rfl | omega | exact?"])
    p += [i+[f"apply {lemma}","all_goals (first | assumption | rfl | solve_by_elim)"],i+[f"simp_all [{lemma}]"],i+[f"zr_forward {lemma}","exact zr_fact"],i+["exact?"]]
    return p

def main():
    p=argparse.ArgumentParser();p.add_argument("--lean",type=Path,required=True);p.add_argument("--proofnet",type=Path,required=True);p.add_argument("--modules",type=Path,required=True);p.add_argument("--out",type=Path,required=True);a=p.parse_args()
    a.out.mkdir(parents=True,exist_ok=True);env=os.environ.copy();env["LEAN_PATH"]=str(a.modules)+":"+env.get("LEAN_PATH","")
    controls=json.loads((ROOT/"experiments/textbook-transfer/worked-controls.json").read_text());m=induce(controls)
    hints=json.loads((ROOT/"experiments/textbook-transfer/hints.json").read_text());rows=[]
    for r in eligible(a.proofnet):
        if r["case"] not in REGRESSION:continue
        r={**r,"prelude":"import ProofBridge\n"+r["prelude"]}
        lemma=hints[r["case"]]["lemma"]
        p=plans(lemma,m)
        result=attempt(r,p,2,str(a.lean.resolve()),a.out,env,64)
        rows.append({**r,"hint":lemma,"result":result})
        print(r["case"],result["proved"],result["stats"],result.get("certificate"),flush=True)
    dump(a.out/"bridge-results.json",{"study":"development regression only; controls were known before induction","motifs":m,"rows":rows})
if __name__=="__main__":main()

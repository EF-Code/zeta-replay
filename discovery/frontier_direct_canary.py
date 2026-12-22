"""Proof-first prefix conditioning on a previously studied target (development only)."""
import argparse,gzip,json,os
from pathlib import Path
from discovery import frontier_proof as fp, frontier_scale_compare as fs, neural_index as ni,stateful_textbook as sc
def main():
    p=argparse.ArgumentParser()
    for k in ("lean","modules","llama","model4","model8","out"):p.add_argument("--"+k,type=Path,required=True)
    a=p.parse_args();a.out=a.out.resolve();a.out.mkdir(parents=True,exist_ok=True);a.tokens=128;a.timeout=60;a.threads=8
    old=json.loads(gzip.decompress((sc.ROOT/"experiments/learned-policy/results.json.gz").read_bytes()))["rows"]
    r=next(x for x in old if x["case"]=="proofnet-186")
    row={k:r[k] for k in ("case","statement","prelude","family","sha256")}
    lean=str(a.lean.resolve());env=dict(os.environ);env["LEAN_PATH"]=str(a.modules.resolve())+":"+env.get("LEAN_PATH","")
    msg="Complete this Lean 4 theorem with only the final proof, no explanation. Keep the exact signature and use no admissions.\n```lean4\n"+row["prelude"]+"\n"+fp.signature(row)+" := by\n  sorry\n```"
    prefix="```lean4\n"+fp.signature(row)+" := by\n  "
    prompt="<|im_start|>user\n"+msg+"<|im_end|>\n<|im_start|>assistant\n"+prefix
    results=[]
    for label,model,sha in (("4B",a.model4,fp.SHA),("8B",a.model8,fs.SHA)):
        if ni.hash_file(model)!=sha:raise ValueError("model hash mismatch")
        a.model=model
        rec=fp.generate(row,a,prompt_override=prompt)
        # A prefilled proof block is eligible only if the model closes it.
        proof=fp.extract(prefix+rec["raw"],row)
        out=fp.check(row,proof,lean,a.out,env)
        results.append({"label":label,"case":row["case"],"generation":rec,"proof":proof,"verification":out})
        sc.dump(a.out/"results.json",{"split":"prior-development; previously solved baseline; not fresh transfer","signature":fp.signature(row),"config":{"tokens":128,"timeout":60,"prompt":"direct prefill"},"rows":results})
        print(label,out["state"],round(rec["seconds"],1),flush=True)
if __name__=="__main__":main()

"""Pinned larger whole-proof model, bounded generation and independent Lean verification."""
from __future__ import annotations
import argparse, collections, concurrent.futures, gzip, hashlib, json, os, re, subprocess, tempfile, textwrap, time
from pathlib import Path
from discovery import stateful_textbook as sc,textbook_transfer as prior,typed_textbook as tt,neural_index as ni

MODEL="tinyopsec/Pythagoras-Prover-4B-GGUF"
BASE="Pythagoras-LM/Pythagoras-Prover-4B"
REV="530e0007e1f8e925eedaf5eab236c6bd3134d989"
SHA="2e2ef65b9c91528ed60cd629c03e70217b5c9c41785b7e3c17f2693866a16023"
RUNTIME="llama.cpp b13602"
SALT="zeta-frontier-whole-v1"
FORBIDDEN=re.compile(r"\b(?:sorry|sorryAx|admit|axiom|unsafe|run_tac|elab|macro|syntax|native_decide|set_option|import|export|namespace|end|theorem|lemma|def|class|instance|structure|inductive|opaque|IO|System|FilePath|implemented_by|eval|compile|Lean)\b|[\x00-\x0b\x0c\x0e-#`]|/-|--")
FENCE=re.compile(r"```(?:lean4|lean)\s*\n(.*?)```",re.S|re.I)
def frozen(root):
    old=[]
    for folder in ("textbook-stateful","typed-textbook","neural-textbook","learned-policy"):
        old+=json.loads(gzip.decompress((sc.ROOT/"experiments"/folder/"cohort.json.gz").read_bytes()))
    exclude={r["case"] for r in old}
    seen={re.sub(r"\s+","",r["statement"]) for r in old}
    count=sc.COUNT
    try:sc.COUNT=10000;eligible=sc.eligible(root)
    finally:sc.COUNT=count
    out=[]
    for family in prior.FAMILIES:
        for r in sorted((r for r in eligible if r["cohort"]=="fresh" and r["family"]==family and r["case"] not in exclude),key=lambda r:sc.sha(SALT+":"+r["case"])):
            key=re.sub(r"\s+","",r["statement"])
            if key in seen:continue
            out.append({**r,"cohort":"frontier-fresh"});seen.add(key);break
    return out

def signature(row):return "theorem zr_textbook_test "+row["statement"]
def normalize(s):return re.sub(r"\s+","",s)
def extract(raw,row):
    """Only a complete fenced Lean proof of the exact named statement.
    All generated imports and other code are discarded, not executed."""
    for block in reversed(FENCE.findall(raw)):
        m=re.search(r"(?m)^theorem\s+zr_textbook_test\b",block)
        if not m:continue
        tail=block[m.start():]
        sep=re.search(r":=\s*by\b",tail)
        if not sep or normalize(tail[:sep.start()])!=normalize(signature(row)):continue
        proof=tail[sep.end():]
        # Preserve tactic indentation, including the common inline 'by exact ...'.
        proof=textwrap.dedent(proof[1:] if proof.startswith("\n") else proof.lstrip()).strip()
        if proof and len(proof.encode())<=16000 and not FORBIDDEN.search(proof):
            return proof
    return None

def make_prompt(row,feedback=None):
    formal=row["prelude"]+"\n\n"+signature(row)+" := by\n  sorry\n"
    msg="Complete the following Lean 4 code:\n\n```lean4\n"+formal+"```\n\nBefore producing the Lean 4 code, give a concise proof plan of at most three short bullets. Then output the complete theorem in one fenced lean4 code block, preserving the exact theorem name and statement. Do not use admissions."
    if feedback:
        msg+="\nThe previous attempt was rejected by Lean. Revise the proof without changing the original theorem statement.\nPrevious proof:\n"+feedback["proof"]+"\nLean diagnostic:\n"+feedback["diagnostic"][:1200]
    return "<|im_start|>user\n"+msg+"<|im_end|>\n<|im_start|>assistant\n"

def generate(row,a,feedback=None,prompt_override=None):
    prompt=prompt_override if prompt_override is not None else make_prompt(row,feedback)
    with tempfile.TemporaryDirectory(dir=a.out) as t:
        p=Path(t)/"prompt.txt";p.write_text(prompt)
        cmd=[str(a.llama.resolve()),"-m",str(a.model.resolve()),"-f",str(p),"--no-conversation","--no-display-prompt","--no-warmup","-c","4096","-n",str(a.tokens),"-t",str(a.threads),"-tb",str(a.threads),"-ngl","0","--temp","0","--seed","123"]
        start=time.perf_counter()
        try:
            x=subprocess.run(cmd,capture_output=True,text=True,timeout=a.timeout)
            stdout=x.stdout; stderr=x.stderr; status="generated" if x.returncode==0 else "runtime_error"
        except subprocess.TimeoutExpired as e:
            stdout=e.stdout or "";stderr=e.stderr or ""
            if isinstance(stdout,bytes):stdout=stdout.decode(errors="replace")
            if isinstance(stderr,bytes):stderr=stderr.decode(errors="replace")
            status="timeout"
        perf=[line for line in stderr.splitlines() if "eval time" in line or "tokens per second" in line]
        # Runtime logs may contain local model paths. Keep performance lines only.
        return {"status":status,"raw":stdout,"seconds":time.perf_counter()-start,"timings":perf,
                "prompt_sha256":sc.sha(prompt),"tokens_cap":a.tokens}

def check(row,proof,lean,work,env):
    if proof is None or not proof.strip() or len(proof.encode())>16000 or FORBIDDEN.search(proof):return {"verified":False,"state":"no_safe_complete_proof"}
    src="import FullProofAudit\n"+sc.prelude(row)+signature(row)+" := by\n  zr_full_proof "+json.dumps(proof,ensure_ascii=False)+"\n#print axioms zr_textbook_test\n"
    parsed=sc.run_lean(lean,work,env,src,timeout=40)
    if not sc.audit(parsed):return {"verified":False,"state":parsed["state"],"diagnostic":parsed["output"][-1800:],"seconds":parsed["seconds"]}
    source=sc.prelude(row)+signature(row)+" := by\n"+"\n".join("  "+line for line in proof.splitlines())+"\n#print axioms zr_textbook_test\n"
    audited=sc.run_lean(lean,work,env,source,timeout=40)
    return {"verified":sc.audit(audited),"state":"verified" if sc.audit(audited) else "replay_failed",
            "diagnostic":audited["output"][-1800:],"seconds":parsed["seconds"]+audited["seconds"],"source":source if sc.audit(audited) else None}

def run(a):
    a.out=a.out.resolve();a.out.mkdir(parents=True,exist_ok=True)
    if ni.hash_file(a.model)!=SHA:raise ValueError("incorrect quantized model")
    lean=str(a.lean.resolve());env=dict(os.environ);env["LEAN_PATH"]=str(a.modules.resolve())+":"+env.get("LEAN_PATH","")
    cohort=frozen(a.proofnet);assert len(cohort)==6
    sc.dump(a.out/"cohort.json",cohort)
    with concurrent.futures.ThreadPoolExecutor(3) as pool:screened=list(pool.map(lambda r:sc.screen_query(r,lean,a.out,env),cohort))
    sc.dump(a.out/"screen.json",screened)
    rows=[r for r in screened if r["elaboration"]=="elaborated"]
    print("FROZEN",len(cohort),"elaborated",len(rows),flush=True)
    done=[]
    for row in rows:
        rec=generate(row,a);proof=extract(rec["raw"],row);v=check(row,proof,lean,a.out,env)
        baseline=sc.attempt(row,tt.plans([]),2,lean,a.out,env,64)
        done.append({**row,"generation":rec,"proof":proof,"verification":v,"baseline64":baseline})
        sc.dump(a.out/"results.json",{"model":MODEL,"base":BASE,"revision":REV,"sha256":SHA,"runtime":RUNTIME,"config":{"tokens":a.tokens,"timeout":a.timeout,"threads":a.threads,"temperature":0,"seed":123},"toolchain":sc.lock(lean,a.proofnet),"cohort_sha256":sc.sha((a.out/"cohort.json").read_bytes()),"rows":done})
        print(row["case"],rec["status"],len(rec["raw"]),v["state"],baseline["proved"],round(rec["seconds"],1),flush=True)
    print("RESULT",sum(r["verification"]["verified"] for r in done),"/",len(done),"baseline",sum(r["baseline64"]["proved"] for r in done),flush=True)

def main():
    p=argparse.ArgumentParser()
    for k in ("lean","modules","proofnet","llama","model","out"):p.add_argument("--"+k,type=Path,required=True)
    p.add_argument("--tokens",type=int,default=640);p.add_argument("--threads",type=int,default=8);p.add_argument("--timeout",type=int,default=110)
    run(p.parse_args())
if __name__=="__main__":main()

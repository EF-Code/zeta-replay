"""Mine bounded matched repair pairs from pinned Mathlib theorem bodies."""
import argparse
from collections import Counter,defaultdict
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile
from textwrap import dedent
from infer_frozen import BASE_REV, ADAPTER_REV

REV="fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
FILES={
    "Mathlib/Data/List/Rotate.lean":"train",
    "Mathlib/Data/Set/Prod.lean":"train",
    "Mathlib/Data/Finset/Powerset.lean":"train",
    "Mathlib/Algebra/Ring/Int/Parity.lean":"validation",
}
AXIOMS={"propext","Classical.choice","Quot.sound"}
HEADER=re.compile(r"^(?:theorem|lemma) +(?P<name>[\w.'?!]+)(?P<suffix>(?=[ \t:{(\[]).*?) := by\s*$")
TEMPLATE='Lean 4 goal state:\n{state}\n\nWrite only the Lean 4 tactic proof body to close the goal.\nNext tactic:\n'
BAD=re.compile(r"\b(?:sorry|admit|unsafe|run_tac|native_decide|add_decl|elab|macro|set_option|Lean|IO|extern|import|theorem|def|axiom|example|initialize|by)\b|[\";#@]|--|/-")
ALLOWED=re.compile(r"^(?:exact|apply|refine|rw|simp|simpa|intro|rfl|omega|assumption|constructor|cases|rcases)\b")

def digest(b):
    return hashlib.sha256(b).hexdigest()

def select(source, file, cap=8):
    rows=[]
    lines=source.splitlines()
    for i,line in enumerate(lines):
        m=HEADER.match(line)
        if not m or i==0:
            continue
        anchor=i
        if lines[i-1].startswith("@[") and lines[i-1].endswith("]"):
            anchor=i-1
        if anchor==0 or lines[anchor-1].strip():
            continue  # no doc comments or multiline attributes can attach to probes
        j=i+1
        while j<len(lines) and (not lines[j].strip() or lines[j].startswith("  ")):
            j+=1
        body=dedent("\n".join(lines[i+1:j])).strip()
        if not 2<=len(body.splitlines())<=12 or not body or re.search(r"\b(?:sorry|admit)\b",body):
            continue
        key=file+"::"+m["name"]
        rows.append({"id":key,"family":file,"split":FILES[file],"line":i+1,"anchor":anchor,
                     "binder_target":m["suffix"],"name":m["name"],"chosen":body})
    return sorted(rows,key=lambda r:digest(r["id"].encode()))[:cap]

def is_candidate(t):
    return (len(t.splitlines())==1 and 0<len(t)<=320
            and not BAD.search(t) and bool(ALLOWED.match(t))
            and all(c.isprintable() for c in t)
            and all(t.count(l)==t.count(r) for l,r in ("()","[]","{}","⟨⟩")))

def instrument(source, rows, bodies, audit):
    lines=source.splitlines()
    marks=[]
    for j,r in sorted(enumerate(rows),key=lambda x:x[1]["anchor"],reverse=True):
        at=r["anchor"]
        probe=["set_option maxHeartbeats 100000 in",
               "set_option linter.unusedVariables false in",
               "set_option linter.unusedSimpArgs false in",
               f"private theorem zrProbe{j:03d}{r['binder_target']} := by",
               "  trace_state"]
        probe.extend("  "+l for l in bodies[r["id"]].splitlines())
        if audit:
            probe.append(f"#print axioms zrProbe{j:03d}")
        lines[at:at]=["",*probe,""]
        marks.append((j,len(probe)))
    ranges={}
    for i,line in enumerate(lines,1):
        m=re.match(r'private theorem zrProbe(\d+)',line)
        if m:
            j=int(m[1]);n=dict(marks)[j]
            ranges[j]=(i-3,i+n-3)
    return "\n".join(lines)+"\n",ranges

def run(lean, source, rows, bodies, kind):
    text,ranges=instrument(source,rows,bodies,True)
    with tempfile.TemporaryDirectory(prefix="zr-mathlib-repair-") as d:
        p=Path(d)/"Replay.lean";p.write_text(text,encoding="utf-8")
        r=subprocess.run([lean,"--json",str(p)],text=True,capture_output=True,timeout=150)
    if r.stderr.strip(): raise RuntimeError(r.stderr[:500])
    log=[json.loads(l) for l in r.stdout.splitlines() if l.strip()]
    covered=lambda i:any(lo<=i<=hi for lo,hi in ranges.values())
    unexpected=[m for m in log if m["severity"]=="error" and not covered(m["pos"]["line"])]
    if unexpected: raise RuntimeError(("error in unmodified Mathlib source",unexpected[:3]))
    results={}
    for j,row in enumerate(rows):
        lo,hi=ranges[j]
        ms=[m for m in log if lo<=m["pos"]["line"]<=hi]
        traces=[m["data"] for m in ms if m["kind"]=="trace"]
        err=[m for m in ms if m["severity"]=="error"]
        if len(traces)!=1:raise RuntimeError((row["id"],kind,ms[:5]))
        audit=[]
        if kind=="source" and err:
            raise RuntimeError((row["id"],kind,ms[:6]))
        if not err:
            receipts=[m["data"] for m in ms if f".zrProbe{j:03d}'" in m["data"]]
            if len(receipts)!=1:raise RuntimeError((row["id"],kind,ms[:6]))
            found=re.search(r"depends on axioms: \[([^\]]*)\]",receipts[0])
            if found:
                audit=[x.strip() for x in found[1].split(",") if x.strip()]
            elif "does not depend on any axioms" not in receipts[0]:
                raise RuntimeError(receipts[0])
            if not set(audit)<=AXIOMS:raise RuntimeError((row["id"],audit))
        if not err:
            label="accepted"
        elif all(m["kind"]=="Tactic.unsolvedGoals" for m in err):
            label="open_goals"
        elif any(re.search("type mismatch",m["data"],re.I) for m in err):
            label="type_mismatch"
        elif any("unknown identifier" in m["data"].lower() or "unknown constant" in m["data"].lower() for m in err):
            label="unknown_name"
        else:
            label="other_rejection"
        results[row["id"]]=dict(state=traces[0],label=label,axioms=audit,
                                  errors=[{"kind":m["kind"],"data":m["data"]} for m in err])
    return results

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--mathlib",type=Path,required=True)
    p.add_argument("--lean",required=True)
    p.add_argument("--out",type=Path,required=True)
    p.add_argument("--generations",type=Path)
    p.add_argument("--prompt-style",choices=("state","source"),default="state")
    a=p.parse_args()
    pin=subprocess.check_output(["git","-C",str(a.mathlib),"rev-parse","HEAD"],text=True).strip()
    if pin!=REV:raise ValueError(f"expected Mathlib {REV}, got {pin}")
    a.out.mkdir(parents=True,exist_ok=True)
    positives={}
    preps={}
    chars={}
    for f in FILES:
        raw=(a.mathlib/f).read_bytes()
        pinned=subprocess.check_output(["git","-C",str(a.mathlib),"show",f"{REV}:{f}"])
        if raw!=pinned:raise ValueError(f"dirty upstream file: {f}")
        st=raw.decode(); rows=select(st,f);chars[f]=digest(raw)
        if not rows:raise ValueError(f"empty cohort {f}")
        preps[f]=(st,rows)
        observed=run(a.lean,st,rows,{r["id"]:r["chosen"] for r in rows},"source")
        for r in rows:positives[r["id"]]=r|observed[r["id"]]
        print("Source checked",f,len(rows),flush=True)
    def render(r):
        if a.prompt_style=="state":
            return TEMPLATE.format(state=r["state"])
        context="\n".join("-- "+line for line in r["state"].splitlines())
        return ("-- Complete this Lean 4 proof using tactics only.\n"+context+
                "\nexample"+r["binder_target"]+" := by\n  ")
    prompts=[{"id":r["id"],"family":r["family"],"arm":"none","prompt":render(r)}
             for r in positives.values()]
    (a.out/"prompts.json").write_text(json.dumps(prompts,ensure_ascii=False,indent=2)+"\n")
    candidate_sets=defaultdict(dict)
    for r in positives.values():
        line=r["chosen"].splitlines()[0]
        if re.match(r"^(intro|apply|rw|constructor|refine|cases|rcases)\b",line) and is_candidate(line):
            candidate_sets["source_prefix"][r["id"]]=line
        # Only straight-line source tactics: no partially cut syntax or tactic block.
        ls=r["chosen"].splitlines()
        if len(ls)>2 and all(is_candidate(x) for x in ls) and all(
            x.count("(")==x.count(")") and x.count("[")==x.count("]") and x.count("⟨")==x.count("⟩")
            for x in ls):
            candidate_sets["source_prefix_minus_last"][r["id"]]="\n".join(ls[:-1])
        direction=re.search(r"\.(mp|mpr)\b",r["chosen"])
        if direction:
            swap=".mpr" if direction[1]=="mp" else ".mp"
            candidate_sets["source_iff_direction_flip"][r["id"]]=(
                r["chosen"][:direction.start()]+swap+r["chosen"][direction.end():])
    rejected_precheck=Counter()
    provenance={}
    if a.generations:
        payload=json.loads(a.generations.read_text());meta=payload["metadata"]
        if meta["prompts_sha256"]!=digest((a.out/"prompts.json").read_bytes()):
            raise ValueError("inference prompt hash mismatch")
        if (meta["base_revision"],meta["adapter_revision"],meta["seeds"])!=(BASE_REV,ADAPTER_REV,[0]):
            raise ValueError("unexpected frozen revisions or sampling contract")
        provenance=meta
        seen=set()
        for rr in payload["rows"]:
            i=rr["id"]; model=rr["model"]; seed=rr["seed"]
            if i not in positives or model not in {"base","adapter"} or (i,model,seed) in seen:
                raise ValueError("unexpected inference row")
            seen.add((i,model,seed))
            t=rr["completion"].strip()
            fence=re.fullmatch(r"```(?:lean4?|Lean)?\n(.*?)\n```",t,re.S)
            if fence:t=fence[1].strip()
            kind=f"{model}_seed{seed}"
            if not is_candidate(t) or "zrProbe" in t or "_private" in t:
                rejected_precheck[kind]+=1
                continue
            candidate_sets[kind][i]=t
        expected={(i,m,0) for i in positives for m in ("base","adapter")}
        if seen!=expected:raise ValueError("incomplete or unmatched inference cohort")
    pairs=[]
    seen_pairs=set()
    excluded=Counter()
    counts=defaultdict(Counter)
    for kind,cands in sorted(candidate_sets.items(),key=lambda k:k[0].startswith("source")):
        for f,(st,rows) in preps.items():
            rs=[r for r in rows if r["id"] in cands]
            if not rs:continue
            results=run(a.lean,st,rs,cands,kind)
            for id_, res in results.items():
                r=positives[id_]
                if res.pop("state")!=r["state"]:raise ValueError(("proof-state drift",id_,kind))
                counts[kind][res["label"]]+=1
                if res["label"] not in {"open_goals","type_mismatch"}:
                    excluded[res["label"]]+=1
                    continue
                key=(id_,cands[id_])
                if key in seen_pairs:continue
                seen_pairs.add(key)
                pairs.append({"id":id_+"::"+kind,"group":r["family"],"split":r["split"],
                              "prompt":r["state"],"chosen":r["chosen"],"rejected":cands[id_],
                              "failure_type":res["label"],"source_line":r["line"],
                              "provenance":kind,"chosen_axioms":r["axioms"],"diagnostics":res["errors"]})
    (a.out/"pairs.jsonl").write_text("".join(json.dumps(r,ensure_ascii=False)+"\n" for r in pairs))
    summary={"mathlib_rev":REV,"prompt_style":a.prompt_style,"source_sha256":chars,"source_counts":dict(Counter(r["family"] for r in positives.values())),
             "split_states":dict(Counter(r["split"] for r in positives.values())),
             "pairs":len(pairs),"candidate_diagnostics":dict(counts),"rejected_by_format_guard":dict(rejected_precheck),
             "excluded_after_lean":dict(excluded),"inference_metadata":provenance}
    (a.out/"results.json").write_text(json.dumps(summary,indent=2,ensure_ascii=False)+"\n")
    print(json.dumps(summary,indent=2,ensure_ascii=False))

if __name__=="__main__":
    main()

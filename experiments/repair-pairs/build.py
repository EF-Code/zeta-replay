"""Generate preference pairs from matched Lean states and fail closed on checker drift."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile

from cases import values

KINDS=("chosen","type_mismatch","open_goals")
HEADER="import Lean\nset_option warningAsError true\nset_option linter.unusedVariables false\nset_option maxHeartbeats 10000\n"
ALLOWED_AXIOMS={"propext","Classical.choice","Quot.sound"}

def scripts(rows, kind):
    source=HEADER.splitlines()
    starts=[]
    for i,row in enumerate(rows):
        starts.append(len(source)+1)
        source.append(f"theorem repair_{i:03d} {row['context']} := by")
        source.append("  trace_state")
        source.extend("  "+line for line in row[kind].splitlines())
        if kind=="chosen":
            source.append(f"#print axioms repair_{i:03d}")
        source.append("")
    return "\n".join(source), starts+[len(source)+2]

def check(lean, path, source, starts, kind):
    path.write_text(source+"\n")
    p=subprocess.run([lean,"--json",str(path)],capture_output=True,text=True,timeout=120)
    if p.stderr.strip():
        raise ValueError(f"Unexpected Lean stderr ({kind})")
    all_msgs=[json.loads(l) for l in p.stdout.splitlines() if l.strip()]
    if (p.returncode==0)!=(kind=="chosen"):
        raise ValueError((kind, p.returncode, [m for m in all_msgs if m['severity']=='error'][:8]))
    matched=[]
    if any(not starts[0]<=m["pos"]["line"]<starts[-1] for m in all_msgs):
        raise ValueError("Lean message outside indexed fixture range")
    for j,(a,b) in enumerate(zip(starts,starts[1:])):
        msgs=[m for m in all_msgs if a<=m["pos"]["line"]<b]
        traces=[m["data"] for m in msgs if m["kind"]=="trace"]
        errs=[m for m in msgs if m["severity"]=="error"]
        if len(traces)!=1 or "⊢" not in traces[0]:
            raise ValueError((kind,j,msgs))
        if kind=="chosen":
            audit=[m["data"] for m in msgs if f"'repair_{j:03d}'" in m["data"]]
            if errs or len(audit)!=1:
                raise ValueError((kind,j,msgs))
            if "does not depend on any axioms" in audit[0]:
                axioms=[]
            else:
                found=re.search(r"depends on axioms: \[([^\]]*)\]",audit[0])
                if found is None: raise ValueError(audit)
                axioms=[a.strip() for a in found[1].split(",") if a.strip()]
            if not set(axioms)<=ALLOWED_AXIOMS:
                raise ValueError((kind,j,axioms))
            matched.append((traces[0],{"axioms":axioms}))
        else:
            if len(errs)!=1:
                raise ValueError((kind,j,msgs))
            e=errs[0]
            if kind=="open_goals":
                if e["kind"]!="Tactic.unsolvedGoals" or "⊢" not in e["data"]:
                    raise ValueError((kind,j,msgs))
            elif not re.search(r"type mismatch|application type mismatch",e["data"],re.I):
                raise ValueError((kind,j,msgs))
            matched.append((traces[0],{"kind":e["kind"],"diagnostic":e["data"]}))
    return matched

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean",required=True)
    p.add_argument("--out",type=Path,required=True)
    a=p.parse_args()
    version=subprocess.check_output([a.lean,"--version"],text=True).strip()
    if "version 4.36.0," not in version:
        raise ValueError("pin Lean 4.36.0")
    rows=list(values())
    assert len({r["context"] for r in rows})==len(rows)
    with tempfile.TemporaryDirectory() as tmp:
        outputs={}
        digests={}
        for k in KINDS:
            src,start=scripts(rows,k)
            digests[k]=hashlib.sha256(src.encode()).hexdigest()
            outputs[k]=check(a.lean,Path(tmp)/(k+".lean"),src,start,k)
    groups={}
    for i,row in enumerate(rows):
        s=row["split"]; g=row["family"]
        assert groups.setdefault(g,s)==s
    a.out.mkdir(parents=True,exist_ok=True)
    counts=Counter()
    states=Counter()
    for split in ("train","validation","control"):
        with (a.out/(split+".jsonl")).open("w",encoding="utf-8",newline="\n") as f:
            for i,row in enumerate(rows):
                if row["split"]!=split:continue
                goal,chosen=outputs["chosen"][i]
                states[split]+=1
                for bad in KINDS[1:]:
                    other,reject=outputs[bad][i]
                    if goal!=other:
                        raise ValueError(("state drift",row["id"],bad))
                    out={"id":row["id"]+"-"+bad,"group":row["family"],"split":split,
                         "prompt":goal,"chosen":row["chosen"],"rejected":row[bad],
                         "failure_type":bad,"chosen_axioms":chosen["axioms"],
                         "checker_kind":reject["kind"],"checker_diagnostic":reject["diagnostic"]}
                    f.write(json.dumps(out,ensure_ascii=False,separators=(",",":"))+"\n")
                    counts[split]+=1
    summary={"lean":version,"proof_states":dict(states),"preference_pairs":dict(counts),
             "families":groups,"generated_source_sha256":digests,
             "file_sha256":{x.name:hashlib.sha256(x.read_bytes()).hexdigest() for x in sorted(a.out.glob("*.jsonl"))}}
    (a.out/"manifest.json").write_text(json.dumps(summary,indent=2)+"\n")
    print(json.dumps(summary,indent=2))

if __name__=="__main__":
    main()

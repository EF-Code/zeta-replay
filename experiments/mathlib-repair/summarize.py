"""Deduplicate checked pairs across prompt-format pilots, retaining provenance."""
import argparse
from collections import Counter
import json
import hashlib
from pathlib import Path

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--state",type=Path,required=True)
    p.add_argument("--source",type=Path,required=True)
    p.add_argument("--out",type=Path,required=True)
    a=p.parse_args()
    out={}
    report={}
    for style,root in (("state",a.state),("source",a.source)):
        rows=[json.loads(line) for line in (root/"pairs.jsonl").read_text().splitlines()]
        r=json.loads((root/"results.json").read_text())
        assert len(rows)==r["pairs"] and r["prompt_style"]==style
        report[style]={k:r[k] for k in ("candidate_diagnostics","rejected_by_format_guard","pairs")}
        for choice in rows:
            obj, kind=choice["id"].rsplit("::",1)
            key=obj,choice["rejected"]
            prov={"prompt_style":style,"candidate":kind}
            if key not in out:
                out[key]={k:v for k,v in choice.items() if k not in ("provenance","id")}
                out[key]["state_id"]=obj
                out[key]["id"]=obj+"::"+hashlib.sha256(choice["rejected"].encode()).hexdigest()[:16]
                out[key]["provenance"]=[]
            if any(out[key][k]!=choice[k] for k in ("prompt","chosen","split","failure_type","source_line")):
                raise ValueError(f"inconsistent duplicate {obj}")
            out[key]["provenance"].append(prov)
    rows=list(out.values())
    for r in rows:
        r["model_generated"]=any(not v["candidate"].startswith("source") for v in r["provenance"])
    report["combined"]={"pairs":len(rows),"unique_states":len({r["state_id"] for r in rows}),
                        "by_split":dict(Counter(r["split"] for r in rows)),
                        "model_generated_by_split":dict(Counter(r["split"] for r in rows if r["model_generated"])),
                        "by_failure_type":dict(Counter(r["failure_type"] for r in rows))}
    a.out.mkdir(parents=True,exist_ok=True)
    (a.out/"pairs.jsonl").write_text("".join(json.dumps(r,ensure_ascii=False)+"\n" for r in rows))
    (a.out/"summary.json").write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps(report,indent=2))

if __name__=="__main__":
    main()

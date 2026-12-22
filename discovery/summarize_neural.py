"""Produce a compact, auditable report from a complete neural textbook run."""
import argparse,collections,json,statistics
from pathlib import Path
from discovery import stateful_textbook as sc

def main():
    p=argparse.ArgumentParser();p.add_argument("--run",type=Path,required=True);p.add_argument("--dense",type=Path,required=True);p.add_argument("--out",type=Path,required=True);a=p.parse_args()
    get=lambda n:json.loads((a.run/n).read_text())
    screened=get("screen.json");cohort=get("cohort.json");ranks=get("ranked.json");results=get("results.json")
    expected={r["case"] for r in screened if r["cohort"]=="neural-fresh" and r["elaboration"]=="elaborated"}
    rows=results["rows"]
    if expected!={r["case"] for r in rows} or results["cohort_sha256"]!=sc.sha((a.run/"cohort.json").read_bytes()):raise ValueError("incomplete or mismatched evaluation")
    hs=[r["hint"] for r in ranks["rows"].values() if "hint" in r]
    metrics={}
    for k in ("coarse_rank","neural_rank","forced_rank"):
        vals=[h[k] for h in hs if h[k] is not None]
        metrics[k]={"ranked":len(vals),"top4":sum(v<=4 for v in vals),"top10":sum(v<=10 for v in vals),"median_rank":statistics.median(vals) if vals else None}
    proof={}
    for arm in rows[0]["arms"]:
        vals=[r["arms"][arm] for r in rows]
        stats=[v.get("stats") or v.get("trace") for v in vals]
        proof[arm]={"verified":sum(v["proved"] for v in vals),"solved_cases":[r["case"] for r in rows if r["arms"][arm]["proved"]],"states":dict(collections.Counter(v["state"] for v in vals)),"instrumented":sum(s is not None for s in stats),"actions":sum(s["actions"] for s in stats if s is not None),"search_seconds":sum(v["seconds"] for v in vals),"replay_seconds":sum(v.get("replay_seconds",0) for v in vals)}
    dense=json.loads((a.dense/"validation.json").read_text())
    result={"cohort":{"frozen":len(cohort),"elaborated":len(expected),"excluded":[{"case":r["case"],"status":r["elaboration"]} for r in screened if r["cohort"]=="neural-fresh" and r["elaboration"]!="elaborated"]},"calibration":{"nominated":len(hs),"exportable":sum(h["available"] for h in hs),"in_natural_pool":sum(h["coarse_rank"] is not None for h in hs),"metrics":metrics},"retriever":{k:v for k,v in ranks.items() if k!="rows"},"fresh_top_four_changed":sum(set(r["coarse"])!=set(r["neural"]) for r in rows),"proofs":proof,"budget":{"width":results["width"],"cap":results["cap"],"lanes":results["lanes"]},"dense_index":{k:v for k,v in dense.items() if k not in ("manifest","hits")}|{"eligible_catalog":dense["manifest"]["count"],"dimension":dense["manifest"]["dimension"]},"toolchain":results["toolchain"]}
    sc.dump(a.out,result)
    print(json.dumps(result,indent=2))
if __name__=="__main__":main()

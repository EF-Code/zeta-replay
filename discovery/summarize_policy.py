"""Compact evidence from an entire frozen learned-policy experiment."""
import argparse,collections,json
from pathlib import Path
from discovery import learned_policy as lp,stateful_textbook as sc
def main():
    p=argparse.ArgumentParser()
    for k in ("run","canaries","conditioning","replay","out"):p.add_argument("--"+k,type=Path,required=True)
    a=p.parse_args()
    get=lambda name:json.loads((a.run/name).read_text())
    screen=get("screen.json");cohort=get("cohort.json");res=get("results.json")
    expected={r["case"] for r in screen if r["elaboration"]=="elaborated"}
    if expected!={r["case"] for r in res["rows"]} or sc.sha((a.run/"cohort.json").read_bytes())!=res["cohort_sha256"]:raise ValueError("incomplete evidence")
    summary={"frozen":len(cohort),"elaborated":len(expected),"excluded":[{"case":r["case"],"elaboration":r["elaboration"]} for r in screen if r["case"] not in expected],
             "config":{k:v for k,v in res.items() if k!="rows"},
             "baseline64":{"proved":sum(r["baseline64"]["proved"] for r in res["rows"]),"cases":[r["case"] for r in res["rows"] if r["baseline64"]["proved"]]},
             "arms":{}}
    for arm in lp.ARM_NAMES:
        vals=[r["arms"][arm] for r in res["rows"]]
        nodes=[n for v in vals for n in v["trace"]]
        proposals=[p for n in nodes for p in n.get("proposals",[])]
        observed=[r for n in nodes for r in n.get("check",{}).get("rows",[])]
        failed=collections.Counter()
        for r in observed:
            if r["applied"]:continue
            d=r.get("diagnostic","").lower()
            key=("unknown_identifier" if "unknown identifier" in d or "unknown constant" in d else
                "type_mismatch" if "type mismatch" in d else "heartbeat" if "heartbeat" in d else "other")
            failed[key]+=1
        changed=sum(1 for v in vals if v["trace"] for n in v["trace"][1:] if n.get("selected_premises")!=v["trace"][0].get("selected_premises"))
        summary["arms"][arm]={"verified":sum(v["verified"] for v in vals),"cases":[r["case"] for r in res["rows"] if r["arms"][arm]["verified"]],
            "candidate_actions":sum(v["candidate_actions"] for v in vals),"prefix_actions":sum(v["replay_prefix_actions"] for v in vals),
            "generated":len(proposals),"terminated":sum(p["eos"] for p in proposals),"admissible":sum(p["action"] is not None for p in proposals),
            "applied":sum(r["applied"] for r in observed),"observed":len(observed),
            "closed_candidates":sum(r["applied"] and not r["goals"] for r in observed),"expanded":len(nodes),"nonroot_expansions":sum(bool(n["prefix"]) for n in nodes),
            "changed_premise_sets":changed,"node_status":dict(collections.Counter(n["status"] for n in nodes)),
            "failure_types":dict(failed),"generation_seconds":sum(n.get("generation_seconds",0) for n in nodes),"aggregate_search_seconds":sum(v["seconds"] for v in vals)}
    summary["canaries"]=[{"case":r["case"],"known_true":r["known_true"],"verified":r["verified"]} for r in json.loads(a.canaries.read_text())["results"]]
    summary["conditioning"]=[{"case":r["case"],"arm":r["arm"],"verified":r["verified"],"steps":r["winner"]["steps"] if r["winner"] else None} for r in json.loads(a.conditioning.read_text())]
    dev=json.loads((a.replay/"prior-development.json").read_text())
    condition=a.replay/"conditioning-replay.json";conditioning=json.loads(condition.read_text()) if condition.exists() else []
    qpath=a.replay/"evaluation-quarantine.json";quarantined=json.loads(qpath.read_text()) if qpath.exists() else []
    summary["replay"]={"prior_proofs":len(dev),"prior_transitions":sum(len(r["transitions"]) for r in dev),"conditioning_transitions":sum(len(r["transitions"]) for r in conditioning),"quarantined_proofs":len(quarantined),"quarantined_transitions":sum(len(r["transitions"]) for r in quarantined)}
    sc.dump(a.out,summary);print(json.dumps(summary,indent=2))
if __name__=="__main__":main()

"""Summarize completed paired generation outcomes without imputing missing cases."""
import argparse,collections,json,re
from pathlib import Path
from discovery import stateful_textbook as sc

def main():
    p=argparse.ArgumentParser()
    for k in ("primary","secondary","out"):p.add_argument("--"+k,type=Path,required=True)
    p.add_argument("--direct",type=Path)
    a=p.parse_args()
    first=json.loads((a.primary/"results.json").read_text())
    second=json.loads((a.secondary/"results.json").read_text())
    screen=json.loads((a.primary/"screen.json").read_text())
    expect=[r["case"] for r in screen if r["elaboration"]=="elaborated"]
    if [r["case"] for r in first["rows"]]!=expect or [r["case"] for r in second["rows"]]!=expect:raise ValueError("comparison incomplete")
    if first["cohort_sha256"]!=second["cohort_sha256"] or first["config"]!=second["config"]:raise ValueError("comparison mismatched")
    def metrics(data):
        rows=data["rows"];times=[]
        for r in rows:
            for l in r["generation"]["timings"]:
                if "prompt eval time" not in l:
                    m=re.search(r"([\d.]+) tokens per second",l)
                    if m:times.append(float(m[1]))
        return {"model":data["model"],"base":data["base"],"revision":data["revision"],"sha256":data["sha256"],
                "proofs_verified":sum(r["verification"]["verified"] for r in rows),"accepted_cases":[r["case"] for r in rows if r["verification"]["verified"]],
                "complete_safe_proposals":sum(r["proof"] is not None for r in rows),
                "generation_states":dict(collections.Counter(r["generation"]["status"] for r in rows)),
                "verification_states":dict(collections.Counter(r["verification"]["state"] for r in rows)),
                "generation_seconds":sum(r["generation"]["seconds"] for r in rows),"reported_tokens_per_second":times}
    result={"frozen":len(screen),"elaborated":len(expect),"excluded":[r["case"] for r in screen if r["case"] not in expect],
            "config":first["config"],"cohort_sha256":first["cohort_sha256"],"4B":metrics(first),"8B":metrics(second),
            "generic64":sum(r["baseline64"]["proved"] for r in first["rows"]),"toolchain":first["toolchain"],
            "paired":[{"case":x["case"],"4B":x["verification"]["verified"],"8B":y["verification"]["verified"],"generic64":x["baseline64"]["proved"]} for x,y in zip(first["rows"],second["rows"])]}
    if a.direct and a.direct.exists():
        d=json.loads(a.direct.read_text());result["direct_development"]=[{"label":r["label"],"verified":r["verification"]["verified"],"state":r["verification"]["state"],"seconds":r["generation"]["seconds"]} for r in d["rows"]]
    sc.dump(a.out,result);print(json.dumps(result,indent=2))
if __name__=="__main__":main()

"""Independent whole-goal conventional control; force each alternative closed."""
import concurrent.futures, json, sys
from pathlib import Path
from pilot import HELD, verify, source

TACTIC = "first | (assumption; done) | (rfl; done) | (solve_by_elim; done) | (simp_all; done) | (omega; done) | (grind; done)"

def test(row):
    case,family,stmt,_,truth = row
    rec = verify(Path(sys.argv[1]),stmt,TACTIC)
    replay = verify(Path(sys.argv[1]),stmt,TACTIC) if rec["accepted"] else None
    good=bool(replay and replay["accepted"])
    return dict(case=case,true=truth,family=family,result=rec,replay=replay,verified=good,
                certificate=source(stmt,TACTIC) if good else None)

if __name__ == "__main__":
    # This stronger control was committed locally before inspecting held pilot scores.
    with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
        rows=list(pool.map(test,HELD))
    out={"tactic":TACTIC,"true_verified":sum(r["true"] and r["verified"] for r in rows),
         "false_verified":sum(not r["true"] and r["verified"] for r in rows),"rows":rows}
    Path(sys.argv[2]).write_text(json.dumps(out,ensure_ascii=False,indent=2)+"\n")
    print({k:v for k,v in out.items() if k!="rows"})

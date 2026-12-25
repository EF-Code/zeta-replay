"""Local execution of emitted Harbor artifacts, without a Harbor/container run."""
from __future__ import annotations
import argparse,json,subprocess,tempfile,tomllib
from pathlib import Path
from .tasks import isolated_context
def main():
    p=argparse.ArgumentParser();p.add_argument("--bundles",type=Path,required=True);p.add_argument("--upstream",type=Path,required=True);p.add_argument("--lean",required=True);p.add_argument("--lake",required=True);a=p.parse_args()
    results=[]
    with tempfile.TemporaryDirectory(prefix="zr-bundle-control-") as temp:
        root=Path(temp);context=root/"context";env,meta=isolated_context(a.upstream,a.lake,a.lean,context)
        for task in sorted(a.bundles.resolve().iterdir()):
            cfg=tomllib.loads((task/"task.toml").read_text());assert cfg["verifier"]["environment_mode"]=="separate"
            work=root/task.name;work.mkdir();candidate=work/"proof.txt";candidate.write_bytes((task/"environment/proof.txt").read_bytes())
            def grade(name):
                reward=work/(name+".reward")
                r=subprocess.run(["python",str(task/"tests/grade.py"),"--task",str(task/"tests/task.json"),"--candidate",str(candidate),
                     "--lean",a.lean,"--context",str(context),"--lean-path",env["LEAN_PATH"],"--reward",str(reward)],capture_output=True,text=True,timeout=60)
                if r.returncode or not reward.is_file():raise ValueError("verifier failed: "+str(r.returncode)+" "+r.stderr[:200])
                return int(reward.read_text())
            nop=grade("nop")
            subprocess.run(["git","apply",str(task/"solution/patch.diff")],cwd=work,check=True)
            oracle=grade("oracle")
            # Only proof.txt is supplied to the private grader. Modifying the
            # visible Context.lean must never affect the reward.
            (work/"Context.lean").write_text("altered learner-visible context")
            replay=grade("altered_context")
            candidate.write_text("sorry\n");invalid=grade("placeholder")
            results.append({"task":task.name,"nop":nop,"oracle":oracle,"altered_visible_context":replay,"placeholder":invalid,
                            "pass":(nop,oracle,replay,invalid)==(0,1,1,0)})
    print(json.dumps({"scope":"local emitted oracle and private grader; no container rollout","results":results},indent=2))
    if not all(r["pass"] for r in results):raise SystemExit(1)
if __name__=="__main__":main()

"""Pre-grade a finite, training-only action table with the pinned Lean kernel.

All candidate text is curated from trusted proof blocks or fixed tactics.
No model-generated code is executed on the Colab host. Open transitions are
retained only when they reproduce the canonical prefix state exactly; other
valid open states are explicitly out of table coverage, not invalid proofs.
"""
from __future__ import annotations
import argparse, concurrent.futures, json, tempfile
from collections import Counter
from pathlib import Path
from .tasks import isolated_context, upstream_tasks, verify, sha

def build(tasks,command,cwd,env,workers=3):
    def one(task):
        states=[]
        prefix=()
        initial=verify(task,prefix,command,cwd,env=env)
        if initial["status"]!="open":raise RuntimeError("initial goal not open")
        state=initial
        for action in task.oracle:
            options=list(dict.fromkeys([action,"rfl","assumption","omega","symm"]))[:4]
            proven=[]
            canonical=verify(task,prefix+(action,),command,cwd,env=env)
            if canonical["status"] not in ("open","solved"):raise RuntimeError("reference failed")
            for candidate in options:
                result=canonical if candidate==action else verify(task,prefix+(candidate,),command,cwd,env=env)
                if result["reward"] is None:raise RuntimeError("verifier infrastructure failure")
                # Only exact canonical action has a certified continuation;
                # equal printed goals do not establish equal Lean state.
                edge="solved" if result["reward"]==1 else "next" if candidate==action and result["status"]=="open" else "uncovered" if result["status"]=="open" else "rejected"
                proven.append({"action":candidate,"edge":edge,"status":result["status"],"reward":result["reward"]})
            states.append({"goals":state["goals"],"options":proven})
            prefix+=(action,)
            state=canonical
        if state["reward"]!=1:raise RuntimeError("not solved")
        return {"name":task.name,"group":task.group,"source_sha256":task.source_sha256,"source_prefix_sha256":sha(task.prefix),"states":states}
    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:
        episodes=list(pool.map(one,tasks))
    return {"schema":"zeta-verified-finite-replay-v1","scope":"training-only, not model generated proof or holdout","episodes":episodes,"counts":dict(Counter(o["edge"] for e in episodes for s in e["states"] for o in s["options"]))}

def main():
    p=argparse.ArgumentParser();p.add_argument("--upstream",type=Path,required=True);p.add_argument("--lean",required=True);p.add_argument("--lake",required=True);p.add_argument("--output",type=Path,required=True);p.add_argument("--workers",type=int,default=3);a=p.parse_args()
    root=a.upstream.resolve()
    cmd=[a.lean,"-DautoImplicit=false","-DrelaxedAutoImplicit=false","-DmaxSynthPendingDepth=3","-Dpp.unicode.fun=true","-DmaxHeartbeats=200000"]
    with tempfile.TemporaryDirectory(prefix="zr-table-") as tmp:
        context=Path(tmp)/"context";env,_=isolated_context(root,a.lake,a.lean,context)
        result=build(upstream_tasks(root),cmd,context,env,a.workers)
    a.output.write_text(json.dumps(result,ensure_ascii=False,indent=2)+"\n")
    print(json.dumps({"episodes":len(result["episodes"]),"states":sum(len(e["states"]) for e in result["episodes"]),"counts":result["counts"]},indent=2))
if __name__=="__main__":main()

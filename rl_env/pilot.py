"""Run oracle, no-op and invalid-action controls on a pinned proof slice."""
from __future__ import annotations
import argparse,json,tempfile,concurrent.futures
from pathlib import Path
from .tasks import Episode,fixture_tasks,upstream_tasks,verify,sha,isolated_context
def audit(tasks,command,cwd,env=None,workers=1):
    def evaluate(t):
        start=verify(t,(),command,cwd,env=env)
        oracle=verify(t,t.oracle,command,cwd,env=env)
        no_op=verify(t,("assumption",),command,cwd,env=env)
        placeholder=verify(t,("sorry",),command,cwd,env=env)
        target_ref=verify(t,(f"exact {t.qualified}",),command,cwd,env=env)
        wrong=verify(t,("exact Nat.zero",),command,cwd,env=env)
        e=Episode(t,command,cwd,env=env);states=[]
        if e.state["status"]=="open":
            for action in t.oracle:states.append(e.step(action))
        return {**t.public(),"oracle_sha256":sha("\n".join(t.oracle)),"initial":start,"oracle":oracle,"no_op":no_op,
                       "placeholder":placeholder,"target_reference":target_ref,"wrong":wrong,"trajectory":states,
                       "pass":start["status"]=="open" and oracle["reward"]==1 and no_op["reward"]==0 and wrong["reward"]==0 and
                       placeholder["status"]=="rejected_action" and target_ref["status"]=="rejected_action" and states and states[-1]["reward"]==1}
    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:return list(pool.map(evaluate,tasks))
def main():
    p=argparse.ArgumentParser();p.add_argument("--lean",required=True);p.add_argument("--upstream",type=Path);p.add_argument("--lake",default="lake");p.add_argument("--workers",type=int,default=1);a=p.parse_args()
    root=Path(__file__).resolve().parents[1]
    tasks=fixture_tasks(root);r={"fixtures":audit(tasks,[a.lean],root)}
    if a.upstream:
        cwd=a.upstream.resolve()
        cmd=[a.lean,"-DautoImplicit=false","-DrelaxedAutoImplicit=false","-DmaxSynthPendingDepth=3","-Dpp.unicode.fun=true","-DmaxHeartbeats=200000"]
        with tempfile.TemporaryDirectory(prefix="zr-context-") as temp:
            context=Path(temp)/"context";env,meta=isolated_context(cwd,a.lake,a.lean,context)
            r["upstream"]=audit(upstream_tasks(cwd),cmd,context,env=env,workers=a.workers)
            r["isolation"]=meta
    print(json.dumps(r,indent=2,ensure_ascii=False))
    if not all(x["pass"] for group in (r["fixtures"],r.get("upstream",[])) for x in group):raise SystemExit(1)
if __name__=="__main__":main()

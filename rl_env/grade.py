"""Grade a proof.txt artifact against the private contract (Harbor or local)."""
from __future__ import annotations
import argparse,json,os
from pathlib import Path
from tasks import Task,verify,MAX_ACTIONS,MAX_ACTION_BYTES,decode_actions
def main():
    p=argparse.ArgumentParser();p.add_argument("--task",type=Path,required=True);p.add_argument("--candidate",type=Path,required=True)
    p.add_argument("--lean",required=True);p.add_argument("--context",type=Path,required=True);p.add_argument("--lean-path",default="")
    p.add_argument("--reward",type=Path,required=True);p.add_argument("--drop-user");a=p.parse_args()
    if a.reward.exists():raise ValueError("reward file already exists")
    task=Task(**json.loads(a.task.read_text()),oracle=())
    if a.candidate.is_symlink() or not a.candidate.is_file() or a.candidate.stat().st_size>MAX_ACTIONS*(MAX_ACTION_BYTES*2+3):
        result={"status":"rejected_artifact","reward":0}
    else:
        try:actions=decode_actions(a.candidate.read_text())
        except (UnicodeError,ValueError):actions=("",)
        env={"PATH":str(Path(a.lean).parent)+":/usr/bin:/bin","HOME":str(a.context),"LC_ALL":"C.UTF-8","LEAN_PATH":a.lean_path}
        result=verify(task,actions,[a.lean,"-DautoImplicit=false","-DrelaxedAutoImplicit=false","-DmaxSynthPendingDepth=3","-Dpp.unicode.fun=true","-DmaxHeartbeats=200000"],a.context,env=env,run_as=a.drop_user)
    print(json.dumps(result,ensure_ascii=False))
    if result["reward"] is None:raise SystemExit(2)
    a.reward.parent.mkdir(parents=True,exist_ok=True);a.reward.write_text(str(result["reward"])+"\n")
if __name__=="__main__":main()

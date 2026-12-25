"""Check actual Harbor trial receipts without exporting task/solution content."""
import argparse,json
from pathlib import Path
def summarize(root:Path,expected:int):
    receipts=[]
    for f in sorted(root.glob("*/result.json")):
        j=json.loads(f.read_text())
        if "trial_name" not in j:continue
        rewards=(j.get("verifier_result") or {}).get("rewards")
        if j.get("exception_info") is not None or j.get("verifier_environment_mode")!="separate" or not rewards or len(rewards)!=1:
            raise ValueError("trial failed or separate verifier not recorded")
        observed=next(iter(rewards.values()))
        if observed!=expected:raise ValueError(f"unexpected reward: {observed}")
        receipts.append({"task_name":j["task_name"],"reward":observed,"verifier_environment_mode":j["verifier_environment_mode"],"task_checksum":j["task_checksum"]})
    if len(receipts)!=1:raise ValueError(f"expected exactly one trial, got {len(receipts)}")
    return receipts[0]
def main():
    p=argparse.ArgumentParser();p.add_argument("jobs",type=Path);p.add_argument("--context",type=Path,required=True);p.add_argument("--output",type=Path,required=True);p.add_argument("--image-id",required=True);p.add_argument("--base-digest",required=True);a=p.parse_args()
    nop=summarize(a.jobs/"nop",0);oracle=summarize(a.jobs/"oracle",1)
    if nop["task_checksum"]!=oracle["task_checksum"]:raise ValueError("task changed between controls")
    a.output.write_text(json.dumps(dict(scope="actual Harbor Docker controls on one upstream task",image_id=a.image_id,base_digest=a.base_digest,context=json.loads(a.context.read_text()),
        direct_isolation_checks="passed",nop=nop,oracle=oracle),indent=2)+"\n")
if __name__=="__main__":main()

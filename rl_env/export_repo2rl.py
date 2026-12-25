"""Emit a custom Lean task through Repo2RLEnv's actual Harbor task emitter.

Container rollout requires an independently provisioned local image containing
the exact Lean/context closure, and separation of agent and verifier. The
export is labeled local_only; it is not a published or runnable image.
"""
from __future__ import annotations
import argparse,dataclasses,difflib,json,re,subprocess,tomllib
from pathlib import Path
from .tasks import Task,upstream_tasks,fixture_tasks,source_for,sha,encode_action,MAX_ACTIONS
PIN="0c2118b5959aad1294fe693ea49cca63569bef33"
def emit(task:Task,out:Path,image:str):
    from repo2rlenv.emitter.harbor import HarborTask,write_harbor_task
    if not re.fullmatch(r"local/[a-z0-9._/-]+:[a-zA-Z0-9._-]+",image):raise ValueError("provide an explicitly local bootstrap image tag")
    private=dataclasses.asdict(task);del private["oracle"]
    patch="".join(difflib.unified_diff([], [encode_action(a)+"\n" for a in task.oracle],fromfile="a/proof.txt",tofile="b/proof.txt"))
    instruction=(f"Complete the theorem in Context.lean. Write proof.txt containing at most {MAX_ACTIONS} restricted Lean tactic blocks, one per line. Encode a multiline block as one JSON string with escaped newlines, retaining Lean indentation relative to its outer tactic. "
                 "Allowed forms include rfl, symm, omega, assumption, exact, rw/simp/simpa/grind, induction/cases, have, obtain, intro/rintro, suffices, refine, constructor, by_cases, generalize, and choose. No commands, metaprograms, placeholders or imports. "
                 "A fixed, separately stored theorem statement and context are graded by Lean; no placeholder or modified theorem is accepted. "
                 "This is a training-only proof reconstruction episode, not a novel conjecture.\n")
    docker=f"FROM {image}\nWORKDIR /workspace\nCOPY Context.lean /workspace/Context.lean\nCOPY --chown=learner:learner proof.txt /workspace/proof.txt\n"
    test='#!/bin/bash\nset -euo pipefail\nmkdir -p /logs/verifier\nchown root:root /tests /logs/verifier\nchmod 0700 /tests\nchmod 0755 /logs/verifier\npython3 /tests/grade.py --task /tests/task.json --candidate /workspace/proof.txt --lean /opt/lean/bin/lean --context /opt/zr-context --lean-path "$(cat /opt/zr-context/lean-path.txt)" --reward /logs/verifier/reward.txt --drop-user leanproof\n'
    spec=HarborTask(name="zr-"+task.name.lower().replace("_","-").replace(".","-"),org="ef-code",description="Lean-native repository-derived proof reconstruction",instruction=instruction,oracle_diff=patch,
       repo2env={"pipeline":"zetareplay_lean","source_repository":task.repository,"source_commit":task.revision,"source_file":task.file,"source_sha256":task.source_sha256,"group":task.group,"reward_kinds":["test_execution"],"quality_status":"exported-local-only"},
       category="formal-mathematics",keywords=["lean","proof-reconstruction"],environment_dockerfile=docker,test_script=test,
       aux_files={"environment/Context.lean":source_for(task,()),"environment/proof.txt":"","tests/task.json":json.dumps(private,ensure_ascii=False),
                  "tests/tasks.py":Path(__file__).with_name("tasks.py").read_text(),"tests/grade.py":Path(__file__).with_name("grade.py").read_text()},
       verifier={"environment_mode":"separate","network_mode":"no-network","user":"root","environment":{"network_mode":"no-network","cpus":2,"memory_mb":4096}},artifacts=[{"source":"/workspace/proof.txt"}])
    path=write_harbor_task(spec,out)
    # Repo2RLEnv's default git apply rewrites the destination directory; the
    # learner is deliberately unable to write /workspace. Apply the canonical
    # patch in scratch, then write only the pre-created learner-owned artifact.
    solve=path/"solution"/"solve.sh"
    solve.write_text("""#!/bin/bash
set -euo pipefail
patch=$(realpath "$(dirname "$0")/patch.diff")
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
cd "$scratch"
touch proof.txt
git apply "$patch"
cat proof.txt > /workspace/proof.txt
""")
    config=tomllib.loads((path/"task.toml").read_text())
    import tomli_w
    config["agent"].update(user="learner",network_mode="no-network")
    config["environment"]={"network_mode":"no-network","cpus":2,"memory_mb":4096}
    (path/"task.toml").write_text(tomli_w.dumps(config))
    assert config["metadata"]["repo2env"]["reproducibility"]["mode"]=="local_only"
    assert config["metadata"]["repo2env"]["reward_kinds"]==["test_execution"]
    assert config["verifier"]["environment_mode"]=="separate"
    assert [p.name for p in (path/"environment").iterdir() if p.name not in {"Dockerfile","Context.lean","proof.txt"}]==[]
    assert not (path/"environment"/"solution").exists() and "oracle" not in json.loads((path/"tests"/"task.json").read_text())
    return path
def main():
    p=argparse.ArgumentParser();p.add_argument("--repo2rl-source",type=Path,required=True);p.add_argument("--upstream",type=Path);p.add_argument("--out",type=Path,required=True);p.add_argument("--bootstrap-image",required=True);a=p.parse_args()
    source=a.repo2rl_source.resolve()
    if subprocess.check_output(["git","rev-parse","HEAD"],cwd=source,text=True).strip()!=PIN:raise ValueError("Repo2RLEnv pin mismatch")
    import sys;sys.path.insert(0,str(source/"src"))
    root=Path(__file__).resolve().parents[1]
    tasks=upstream_tasks(a.upstream.resolve()) if a.upstream else fixture_tasks(root)
    results=[]
    for t in tasks:
        dest=a.out/("zr-"+t.name.lower().replace("_","-").replace(".","-"))
        if dest.exists():raise ValueError("output exists")
        d=emit(t,a.out,a.bootstrap_image)
        from repo2rlenv.validation import validate_task
        findings=validate_task(d,tomllib.loads((d/"task.toml").read_text()),oracle=True)
        if any(x.severity=="error" for x in findings):raise ValueError("Repo2RLEnv static validation failed")
        results.append({"static_findings":[dataclasses.asdict(x) for x in findings],"task":d.name,"manifest_sha256":sha((d/"task.toml").read_bytes()),"reference_patch_sha256":sha((d/"solution/patch.diff").read_bytes()),"private_contract_sha256":sha((d/"tests/task.json").read_bytes()),"status":"emitted-local-only"})
    print(json.dumps({"repo2rlenv_revision":PIN,"bundles":results},indent=2))
if __name__=="__main__":main()

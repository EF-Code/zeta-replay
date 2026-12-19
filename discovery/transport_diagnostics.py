"""Opt-in structural telemetry for fixed seen cases; no benchmark rescore."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
from . import textbook_auto_wide as wide
from . import textbook_transfer as tb

CASES=("Real.isFiniteMeasure_restrict_Ioo","Quot.compactSpace",
       "MeasureTheory.isProbabilityMeasure_comap_down","Finite.Set.finite_biUnion'",
       "previous-nonclass-graph-intersection")
PATTERN=re.compile(r"zr_transport_telemetry (reason=[a-z_]+(?: [a-z_]+=[0-9]+)+)")
RESERVE=10_000


def parse(text):
    rows=[]
    for line in text.splitlines():
        found=PATTERN.search(line)
        if found:
            rows.append({k:v if k=="reason" else int(v)
                         for token in found[1].split() for k,v in [token.split("=",1)]})
    return rows


def run(lean, root, leaf=False):
    from . import transport_replay as rep
    if subprocess.check_output(["git","-C",str(root),"rev-parse","HEAD"],text=True).strip()!=rep.MATHLIB:
        raise ValueError("Mathlib revision mismatch")
    source=rep.ROOT/"lean/ZrTransportDiagnostics.lean"
    candidates={r["id"]:r for r in json.loads((rep.BENCH/"manifest.json").read_text())["selected"]}
    controls={r["id"]:r for r in wide.CONTROLS}
    prior_env=os.environ.get("LEAN_PATH")
    result=[]
    with tempfile.TemporaryDirectory() as work:
        lib=Path(work)
        (lib/source.name).write_bytes(source.read_bytes())
        subprocess.run([lean,"-o",source.with_suffix(".olean").name,source.name],cwd=lib,check=True,timeout=tb.SECONDS)
        os.environ["LEAN_PATH"]=work+os.pathsep+(prior_env or "")
        try:
            for name in CASES:
                guard=name in controls
                row=rep.replay_spec((controls if guard else candidates)[name],guard)
                row["prelude"]=row["prelude"].replace("import ZrTransportAuto","import ZrTransportDiagnostics")
                route="zr_transport_leaf_diagnose" if leaf else "zr_transport_diagnose"
                snippet=f"intros\n{route} {RESERVE}"
                script=tb.render(row,snippet).replace(f"theorem {tb.ID} ",f"noncomputable def {tb.ID} ",1)
                file=lib/"Profile.lean"
                file.write_text(script)
                try:
                    out=subprocess.run([lean,"--json",str(file)],cwd=root,text=True,capture_output=True,timeout=tb.SECONDS)
                except subprocess.TimeoutExpired:
                    result.append(dict(id=name,state="timeout",trace=[]))
                    continue
                trace=parse(out.stdout+"\n"+out.stderr)
                status="rejected" if out.returncode else "audit_pending"
                entry=dict(id=name,state=status,trace=trace,source_sha256=tb.digest(script.encode()))
                if not out.returncode:
                    a=tb.check(lean,root,script,True)
                    entry.update(state=a["state"],axioms=a.get("axioms"),independent_replay=a["state"])
                result.append(entry)
        finally:
            if prior_env is None:
                os.environ.pop("LEAN_PATH",None)
            else:
                os.environ["LEAN_PATH"]=prior_env
    return dict(scope="structural diagnostic on fixed seen cases; not scored",ordinary_leaf=leaf,
                hard_cap_heartbeats=tb.HEARTBEATS,hard_cap_seconds=tb.SECONDS,reserve_heartbeats=RESERVE,
                diagnostic_sha256=tb.digest(source.read_bytes()),rows=result)


def main():
    from . import transport_replay as rep
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--mathlib",type=Path,required=True)
    p.add_argument("--lean",required=True)
    p.add_argument("--out",type=Path)
    p.add_argument("--leaf",action="store_true")
    a=p.parse_args()
    result=run(rep.compiler(a.lean),a.mathlib.resolve(),leaf=a.leaf)
    if a.out:
        tb.dump(a.out,result)
    print(json.dumps(result,indent=2))


if __name__=="__main__":
    main()

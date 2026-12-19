"""Compile the optional Lean 4.34 transport tactic or replay fixed audited receipts."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from . import textbook_auto_transport as prior
from . import textbook_auto_wide as wide
from . import textbook_transfer as tb

ROOT = Path(__file__).resolve().parents[1]
MODULE = ROOT / "lean/ZrTransportAuto.lean"
FIXTURES = ROOT / "experiments/textbook-transport"
BENCH = ROOT / "experiments/textbook-auto-statement-only"
LEAN_VERSION = "4.34.0"
MATHLIB = "5ed2965256430c3649e86755f9576b54eca72435"
NATIVE = "intros\n" + prior.NATIVE + "\n  | (aesop (config := {maxRuleApplications := 64, maxGoals := 32, maxRuleApplicationDepth := 12}); done)"
TACTICS = {"native": NATIVE, "automatic": NATIVE + "\n  | zr_auto_transport"}
SIMPLE_ID = re.compile(r"[A-Za-z_][\w']*(?:\.[A-Za-z_][\w']*)*\Z")


def compiler(executable):
    path = shutil.which(executable)
    if not path:
        raise ValueError("Lean executable not found")
    path = str(Path(path).resolve())
    if f"version {LEAN_VERSION}" not in subprocess.check_output([path, "--version"], text=True):
        raise ValueError(f"expected Lean {LEAN_VERSION}")
    return path


def build(lean, dest):
    dest.mkdir(parents=True, exist_ok=True)
    output = dest / "ZrTransportAuto.olean"
    with tempfile.TemporaryDirectory() as work:
        local = Path(work) / MODULE.name
        local.write_bytes(MODULE.read_bytes())
        subprocess.run([lean, "-o", str(output), local.name], cwd=work,
                       check=True, timeout=tb.SECONDS)
    return output


def smoke(lean):
    with tempfile.TemporaryDirectory() as work:
        lib = Path(work)
        build(lean, lib)
        for name in ("ZrTransportFixtures.lean", "ZrTransportControl.lean"):
            shutil.copyfile(FIXTURES / name, lib / name)
        env = {**os.environ, "LEAN_PATH": str(lib)}
        subprocess.run([lean, "-o", "ZrTransportFixtures.olean", "ZrTransportFixtures.lean"],
                       cwd=lib, env=env, check=True, timeout=tb.SECONDS)
        for _ in range(2):
            log = subprocess.check_output([lean, "ZrTransportControl.lean"], cwd=lib,
                                          env=env, text=True, timeout=tb.SECONDS)
            for name in ("localTransport","indexedTransport","honestAbstention"):
                if f"'{name}' does not depend on any axioms" not in log:
                    raise RuntimeError(f"missing closed smoke certificate: {name}")
            if "zr-transport selected h" not in log or "zr-transport selected discloseIndex" not in log:
                raise RuntimeError("selector did not use both local and indexed sources")
        print("3 axiom-free controls, each independently replayed")


def replay_spec(row, control):
    if not SIMPLE_ID.fullmatch(row["module"]):
        raise ValueError("invalid module name")
    if not control and not SIMPLE_ID.fullmatch(row["id"]):
        raise ValueError("invalid target declaration name")
    mask = "" if control else f'\nattribute [-instance] {row["id"]}'
    type_expr = row["type_expr"] if control else f'type_of% @{row["id"]}'
    return dict(prelude=f'import ZrTransportAuto\nimport Aesop\nimport {row["module"]}'+mask,
                statement=": "+type_expr)


def replay(lean, root):
    rev=subprocess.check_output(["git","-C",str(root),"rev-parse","HEAD"],text=True).strip()
    if rev!=MATHLIB:
        raise ValueError("Mathlib commit differs from the fixed benchmark")
    manifest=BENCH/"manifest.json"
    saved_file=BENCH/"results.json"
    catalog=json.loads(manifest.read_text())
    saved=json.loads(saved_file.read_text())
    if saved["selection_sha256"]!=tb.digest(manifest.read_bytes()) or saved["selector_sha256"]!=tb.digest(MODULE.read_bytes()):
        raise ValueError("fixed receipt/source drift")
    targets={r["id"]:r for r in catalog["selected"]}
    guard={r["id"]:r for r in wide.CONTROLS}
    out=[]
    with tempfile.TemporaryDirectory() as work:
        build(lean,Path(work))
        previous=os.environ.get("LEAN_PATH")
        os.environ["LEAN_PATH"]=work+os.pathsep+(previous or "")
        try:
            for row in saved["rows"]:
                ident=row["id"]
                control=row["stage"]=="reused_guard"
                choice=(guard if control else targets)[ident]
                if not control and tb.digest((root/choice["source"]).read_bytes())!=row["source_sha256"]:
                    raise ValueError(f"source changed: {ident}")
                for arm,initial in row["arms"].items():
                    if initial["state"]!="proved":
                        continue
                    spec=replay_spec(choice,control)
                    script=tb.render(spec,TACTICS[arm]).replace(
                        f"theorem {tb.ID} ",f"noncomputable def {tb.ID} ",1)
                    if tb.digest(script.encode())!=initial["proof_sha256"]:
                        raise ValueError(f"generated script differs: {ident}/{arm}")
                    v=tb.check(lean,root,script,True)
                    if v["state"]!="proved" or v.get("axioms")!=initial["axioms"]:
                        raise RuntimeError(f"independent audit did not reproduce {ident}/{arm}: {v}")
                    out.append(dict(id=ident,arm=arm,axioms=v["axioms"],proof_sha256=initial["proof_sha256"]))
        finally:
            if previous is None:
                os.environ.pop("LEAN_PATH",None)
            else:
                os.environ["LEAN_PATH"]=previous
    return dict(benchmark="fixed statement-only accepted scripts",fresh_and_guard_witnesses=len(out),
                receipt_sha256=tb.digest(saved_file.read_bytes()),replayed=out)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean",default="lean")
    commands=p.add_subparsers(dest="action",required=True)
    compile_p=commands.add_parser("compile", help="build the opt-in tactic .olean")
    compile_p.add_argument("--out-dir",type=Path,required=True)
    commands.add_parser("smoke", help="independently replay three core controls")
    replay_p=commands.add_parser("replay", help="replay fixed public benchmark successes")
    replay_p.add_argument("--mathlib",type=Path,required=True)
    replay_p.add_argument("--out",type=Path)
    diag=commands.add_parser("diagnose", help="attribute fixed seen-case transport outcomes")
    diag.add_argument("--mathlib",type=Path,required=True)
    diag.add_argument("--out",type=Path)
    diag.add_argument("--leaf",action="store_true", help="opt in to the known-case ordinary leaf exercise")
    a=p.parse_args()
    lean=compiler(a.lean)
    if a.action=="compile":
        print(build(lean,a.out_dir.resolve()))
    elif a.action=="smoke":
        smoke(lean)
    else:
        if a.action=="diagnose":
            from . import transport_diagnostics
            r=transport_diagnostics.run(lean,a.mathlib.resolve(),leaf=a.leaf)
        else:
            r=replay(lean,a.mathlib.resolve())
        if a.out:
            tb.dump(a.out,r)
        print(json.dumps(r,indent=2))


if __name__=="__main__":
    main()

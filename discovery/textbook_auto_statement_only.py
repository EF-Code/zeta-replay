"""Run a source-body-blind natural cohort against a stronger native control."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time

from . import scan_transport_statement_only as scanner
from . import textbook_auto_transport as prior
from . import textbook_transfer as tb

SELECTOR = "2443e7681bfe63cc777de7624884e663173ea404"
CONTROLS = (
    dict(id="previous-false-graph-edge", module="Mathlib.Combinatorics.SimpleGraph.Basic",
         type_expr="Nonempty ((⊥ : SimpleGraph Bool).edgeSet)"),
    dict(id="previous-nonclass-graph-intersection", module="Mathlib.Combinatorics.SimpleGraph.Basic",
         type_expr="∀ {V : Type*} (G H : SimpleGraph V), (G ⊓ H).edgeSet = G.edgeSet ∩ H.edgeSet"),
)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    for name in ("mathlib","manifest","prior-wide","out"):
        p.add_argument("--"+name,required=True,type=Path)
    p.add_argument("--lean",required=True)
    p.add_argument("--gate", type=Path)
    a=p.parse_args()
    root=a.mathlib.resolve()
    m=json.loads(a.manifest.read_text())
    earlier=[x["source"] for x in json.loads(a.prior_wide.read_text())["selected"]]
    if json.dumps(scanner.inventory(root,m["available_modules"],earlier),sort_keys=True)!=json.dumps(m,sort_keys=True):
        raise RuntimeError("source inventory drift")
    if "version 4.34.0" not in subprocess.check_output([a.lean,"--version"],text=True):
        raise RuntimeError("Lean pin drift")
    code=subprocess.check_output(["git","show",f"{SELECTOR}:lean/ZrTransportAuto.lean"])
    native = "intros\n" + prior.NATIVE + "\n  | (aesop (config := {maxRuleApplications := 64, maxGoals := 32, maxRuleApplicationDepth := 12}); done)"
    tactics = {"native": native, "automatic": native+"\n  | zr_auto_transport"}
    if a.gate:
        tactics["gated"] = native+"\n  | zr_gated_transport"
    old_path=os.environ.get("LEAN_PATH","")
    with tempfile.TemporaryDirectory() as name:
        lib=Path(name)
        (lib/"ZrTransportAuto.lean").write_bytes(code)
        subprocess.run([a.lean,"-o","ZrTransportAuto.olean","ZrTransportAuto.lean"],cwd=lib,
                       check=True,timeout=tb.SECONDS)
        os.environ["LEAN_PATH"]=str(lib)+os.pathsep+old_path
        if a.gate:
            gate = a.gate.read_bytes()
            (lib/"ZrTransportGate.lean").write_bytes(gate)
            subprocess.run([a.lean,"-o","ZrTransportGate.olean","ZrTransportGate.lean"],
                           cwd=lib,check=True,timeout=tb.SECONDS)
            prelude = "import ZrTransportGate\nclass GateReady (b : Bool) : Prop where\n  ready : b = true\ninstance : GateReady true := ⟨rfl⟩"
            for stmt, expected in ((": ∀ (b : Bool), b = true → GateReady b","proved"),
                                   (": GateReady false","rejected")):
                v = tb.check(a.lean, root, tb.render(dict(prelude=prelude,statement=stmt),
                             "intros; zr_gated_transport"), True)
                if (v["state"] != expected or
                    (expected == "rejected" and "zr-gate: abstained" not in str(v))):
                    raise RuntimeError(f"gate canary failed: {v}")
        for stmt,tactic,state in ((": True","trivial","proved"),(": False","sorry","audit_rejected")):
            if tb.check(a.lean,root,tb.render(dict(prelude="",statement=stmt),tactic),True)["state"]!=state:
                raise RuntimeError("axiom canary")
        def try_case(item):
            is_control="type_expr" in item
            key=item["id"]
            mask="" if is_control else f"\nattribute [-instance] {key}"
            type_expr=item["type_expr"] if is_control else f"type_of% @{key}"
            spec=dict(prelude=f'import {"ZrTransportGate" if a.gate else "ZrTransportAuto"}\nimport Aesop\nimport {item["module"]}'+mask,
                      statement=": "+type_expr)
            e=tb.check(a.lean,root,tb.render(spec,None),False)
            rec=dict(id=key,module=item["module"],stage="reused_guard" if is_control else "fresh_source",
                     source_sha256=item.get("source_sha256"),elaboration=e["state"],arms={})
            if e["state"]!="elaborated":
                rec["elaboration_errors"]=[s[:300] for l,s in e.get("messages",()) if l in ("error","process")][:2]
                return rec
            order=tuple(tactics)
            order_key=int(tb.digest(key.encode())[:2],16)
            if a.gate:
                from itertools import permutations
                order=tuple(permutations(order))[order_key%6]
            elif order_key%2:
                order=order[::-1]
            rec["order"]=order
            for arm in order:
                script=tb.render(spec,tactics[arm]).replace(
                    f"theorem {tb.ID} ", f"noncomputable def {tb.ID} ", 1)
                start=time.monotonic()
                v=tb.check(a.lean,root,script,True, include_success_messages=arm=="gated")
                data=dict(state=v["state"],wall_seconds=round(time.monotonic()-start,4),
                          proof_sha256=tb.digest(script.encode()))
                if arm=="gated":
                    messages=str(v.get("messages",[]))
                    data["gate"]=("dispatched" if "zr-gate: dispatched" in messages else
                                  "abstained" if "zr-gate: abstained" in messages else "not_observed")
                if v["state"]=="proved":
                    check=tb.check(a.lean,root,script,True)
                    data.update(tactic=tactics[arm],axioms=v["axioms"],independent_replay=check["state"])
                    if check["state"]!="proved" or check.get("axioms")!=v["axioms"]:
                        data.update(state="verification_disagreed",replay_axioms=check.get("axioms"),
                                    replay_errors=[s[:300] for l,s in check.get("messages",()) if l=="error"][:2])
                else:
                    data["diagnostic"]=[s[:200] for l,s in v.get("messages",()) if l in ("error","process")][:1]
                rec["arms"][arm]=data
            return rec
        receipt=dict(selection_sha256=tb.digest(a.manifest.read_bytes()),selector_sha256=tb.digest(code),
                     runner_sha256=tb.digest(Path(__file__).read_bytes()),intended=len(m["selected"]),
                     native_aesop=dict(maxRuleApplications=64,maxGoals=32,maxRuleApplicationDepth=12),rows=[])
        if a.gate:
            receipt["gate_sha256"]=tb.digest(gate)
        with ThreadPoolExecutor(max_workers=2) as pool:
            for row in pool.map(try_case,[*m["selected"],*CONTROLS]):
                receipt["rows"].append(row)
                temp=a.out.with_suffix(".partial")
                tb.dump(temp,receipt)
                temp.replace(a.out)
                print(row["id"],row["elaboration"],{k:v["state"] for k,v in row["arms"].items()},flush=True)


if __name__=="__main__":
    main()

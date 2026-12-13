"""Automatically find and certify small-modulus obstructions."""
from __future__ import annotations

import argparse
import ast
from itertools import product
import json
from pathlib import Path
import re
import shutil

from discovery import contest_gate as contest, recursive as core, staged_gate

LIB = contest.ROOT / "Modular.lean"
MODULI = tuple(range(2, 32))
HEAD = re.compile(r"^\(([A-Za-z_ ]+) : ℤ\)\s*:\s*(.*?)\s*≠\s*(.*)$", re.S)
Ops = {ast.Add:"+", ast.Sub:"-", ast.Mult:"*", ast.Pow:"^"}
Rules = {ast.Add:"add", ast.Sub:"sub", ast.Mult:"mul"}


def parse(stat):
    match = HEAD.fullmatch(stat)
    if not match:
        return None
    names = tuple(match[1].split())
    if not 0 < len(names) <= 2 or len(set(names)) != len(names):
        return None
    try:
        a,b = (ast.parse(s.strip().replace("^","**"), mode="eval").body for s in match.groups()[1:])
    except SyntaxError:
        return None

    def valid(e):
        if isinstance(e,ast.Name):
            return e.id in names
        if isinstance(e,ast.Constant):
            return type(e.value) is int and 0 <= e.value <= 1000000
        if isinstance(e,ast.BinOp) and type(e.op) in Ops:
            return valid(e.left) and valid(e.right) and (
                not isinstance(e.op,ast.Pow) or isinstance(e.right,ast.Constant) and e.right.value <= 12)
        return False

    if len(list(ast.walk(a))) + len(list(ast.walk(b))) > 100 or not (valid(a) and valid(b)):
        return None
    return names,a,b


def value(e, assignment, m):
    if isinstance(e,ast.Name):
        return assignment[e.id]
    if isinstance(e,ast.Constant):
        return e.value % m
    x = value(e.left,assignment,m)
    if isinstance(e.op,ast.Pow):
        return pow(x,e.right.value,m)
    y = value(e.right,assignment,m)
    return ({ast.Add:x+y, ast.Sub:x-y, ast.Mult:x*y}[type(e.op)]) % m


def find(match):
    names,a,b = match
    tested = []
    for m in MODULI:
        witness = next((vs for vs in product(range(m), repeat=len(names))
                        if value(a,dict(zip(names,vs)),m) == value(b,dict(zip(names,vs)),m)),None)
        tested.append({"modulus":m,"collision":witness})
        if witness is None:
            return m,tested
    return None,tested


def expr(e, replace):
    if isinstance(e,ast.Name):
        return replace[e.id]
    if isinstance(e,ast.Constant):
        return f"({e.value} : Int)"
    x = expr(e.left,replace)
    y = str(e.right.value) if isinstance(e.op,ast.Pow) else expr(e.right,replace)
    return f"({x} {Ops[type(e.op)]} {y})"


def relation(e, m):
    if isinstance(e,ast.Name):
        return f"zr_eq_{e.id}"
    if isinstance(e,ast.Constant):
        return f"(show ({e.value} : Int) % {m} = ({e.value} : Int) % {m} from rfl)"
    x = relation(e.left,m)
    if isinstance(e.op,ast.Pow):
        return f"(ZetaReplay.Modular.pow {x} {e.right.value})"
    return f"(ZetaReplay.Modular.{Rules[type(e.op)]} {x} {relation(e.right,m)})"


def prove(match, m):
    names,a,b = match
    lines = ["intro zr_claim"]
    for n in names:
        lines += [
            f"have zr_lo_{n} : 0 ≤ {n} % {m} := Int.emod_nonneg _ (by decide)",
            f"have zr_hi_{n} : {n} % {m} < {m} := Int.emod_lt_of_pos _ (by decide)",
            f"let zr_r_{n} : Fin {m} := ⟨({n} % {m}).toNat, by omega⟩",
            f"have zr_eq_{n} : {n} % {m} = (zr_r_{n}.val : Int) % {m} := by",
            f"  change {n} % {m} = (({n} % {m}).toNat : Int) % {m}",
            f"  rw [Int.toNat_of_nonneg zr_lo_{n}, Int.emod_emod]",
        ]
    variables = {n:f"(zr_r_{n}.val : Int)" for n in names}
    binders = " ".join(f"zr_r_{n}" for n in names)
    lines += [
        f"have zr_obstruction : ∀ ({binders} : Fin {m}), {expr(a,variables)} % {m} ≠ {expr(b,variables)} % {m} := by decide +kernel",
        f"exact zr_obstruction {binders} ({relation(a,m)}.symm.trans ((congrArg (fun t : Int => t % {m}) zr_claim).trans {relation(b,m)}))"
    ]
    # The original theorem already has its explicit parameters in context.
    return "\n".join(lines)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean",default="lean")
    p.add_argument("--run",required=True,type=Path)
    p.add_argument("--out",required=True,type=Path)
    a = p.parse_args()
    lean=shutil.which(a.lean)
    if not lean:
        p.error("Lean executable not found")
    lean=str(Path(lean).absolute())
    gate=json.loads((a.run/"residual.json").read_text())
    rows=[r for f in gate["screens"].values() for r in json.loads((a.run/f["file"]).read_text())]
    result, proofs, controls = [], {}, []
    for row in rows:
        if row["id"] not in gate["ids"]:
            continue
        pos = parse(row["statement"])
        if pos is None:
            continue
        m, trace=find(pos)
        accepted=False
        reason="no obstruction in bound"
        if m is not None:
            key="modular_"+row["id"]
            code=contest.render(row,key,prove(pos,m),LIB.read_text())+f"\n#print axioms {key}\n"
            accepted, reason=staged_gate.check(lean,code,key)
            if accepted:
                proofs[key+".lean"]=code
                rejected = next((x["modulus"] for x in trace if x["collision"] is not None), None)
                if rejected is not None:
                    guard = key + "_incorrect_modulus"
                    bad_code = contest.render(row,guard,prove(pos,rejected),LIB.read_text())+f"\n#print axioms {guard}\n"
                    false_accepted, why = staged_gate.check(lean,bad_code,guard)
                    if false_accepted:
                        raise RuntimeError("a modulus with a recorded collision passed")
                    controls.append({"id":row["id"],"incorrect_modulus":rejected,"accepted":False,"message":why})
        result.append({"id":row["id"],"modulus":m,"trace":trace,"proved":accepted,"message":reason})
        print(row["id"],m,accepted,reason,flush=True)
    bad=parse("(x y : ℤ) : x ^ 2 ≠ y ^ 2")
    if find(bad)[0] is not None:
        raise RuntimeError("false control received an obstruction")
    a.out.mkdir(parents=True,exist_ok=True)
    cert=core.write(a.out,"modular-certificates.json",core.canonical(proofs))
    core.write(a.out,"modular.json",core.canonical({"cases":result,"certificate":cert,
        "tested_moduli":MODULI,"residual_count":len(gate["ids"]),"false_control_rejected":True,
        "incorrect_modulus_controls": controls}))


if __name__ == "__main__":
    main()

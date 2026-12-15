"""Build experimental relation-gated tactic copies without touching production."""
import argparse
import os
from pathlib import Path
import subprocess

ROOT=Path(__file__).resolve().parents[2]


def replace_once(s, before, after):
    if s.count(before)!=1:
        raise ValueError("production source no longer matches the experiment pin")
    return s.replace(before,after)


def attach_gate(source):
    source=replace_once(source, "(bounded : Bool := false) : TacticM (Option (Array Name))",
                        "(bounded : Bool := false) (headGate : Bool := false) : TacticM (Option (Array Name))")
    source=replace_once(source, "          if eligible env name then\n            if let some pair := score targetSymbols contextSymbols name thm.type then",
                        """          let head := target.getAppFn.constName?
          let sameHead := head.isSome && head == (resultType thm.type).getAppFn.constName?
          if eligible env name && (!headGate || sameHead) then
            if let some pair := score targetSymbols contextSymbols name thm.type then""")
    return source + """

namespace ZetaReplay

private def reportHeadComparison (matchRelation : Bool) : TacticM Unit := do
  let result ← rankAccessiblePremisesRaw false true none 8 false matchRelation
  let names := (result.getD #[]).map Name.toString
  logInfo m!"zr-head-json {(toJson names).compress}"

elab "zr_head_scope" : tactic => reportHeadComparison false
elab "zr_head_relation" : tactic => reportHeadComparison true

end ZetaReplay
"""


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("output",type=Path)
    p.add_argument("--lean",default="lean")
    a=p.parse_args()
    out=a.output.resolve()
    if out==(ROOT/"lean").resolve():
        raise ValueError("use a separate output directory")
    out.mkdir(parents=True,exist_ok=True)
    for name in ("ForwardApply","StateSearch","PremiseRank"):
        file=name+".lean"
        source=(ROOT/"lean"/file).read_text()
        first,rest=source.split("\n",1)
        if not first.startswith("import "):
            raise ValueError("unexpected import header")
        if name=="PremiseRank":
            rest=attach_gate(rest)
        (out/file).write_text("module\npublic meta "+first+"\n\npublic meta section\n"+rest)
        subprocess.run([a.lean,"-o",name+".olean",file],cwd=out,
                       env=os.environ|{"LEAN_PATH":str(out)},check=True)


if __name__=="__main__":
    main()

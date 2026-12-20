"""Supplementary audit: check that replayed successes do not use the masked target."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile

from . import textbook_auto_statement_only as runner
from . import textbook_transfer as tb

AUDIT = r"""
set_option maxHeartbeats 0 in
run_cmd do
  let env ← Lean.getEnv
  let target := `TARGET_NAME
  let mut todo := #[`zr_textbook_test]
  let mut seen : Lean.NameSet := {}
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    if c == target then
      throwError "masked declaration used: {target}"
    unless seen.contains c do
      seen := seen.insert c
      if let some info := env.find? c then
        todo := todo ++ info.type.getUsedConstants
        if let some val := info.value? (allowOpaque := true) then
          todo := todo ++ val.getUsedConstants
"""


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for key in ("lean", "mathlib", "receipt", "out"):
        p.add_argument("--" + key, type=Path, required=True)
    p.add_argument("--gate", type=Path)
    a = p.parse_args()
    rows = json.loads(a.receipt.read_text())["rows"]
    results = []
    with tempfile.TemporaryDirectory() as tmp:
        lib = Path(tmp)
        (lib / "ZrTransportAuto.lean").write_bytes(subprocess.check_output(
            ["git", "show", f"{runner.SELECTOR}:lean/ZrTransportAuto.lean"]))
        subprocess.run([a.lean, "-o", "ZrTransportAuto.olean", "ZrTransportAuto.lean"],
                       cwd=lib, check=True, timeout=tb.SECONDS)
        os.environ["LEAN_PATH"] = str(lib) + os.pathsep + os.environ.get("LEAN_PATH", "")
        if a.gate:
            (lib / "ZrTransportGate.lean").write_bytes(a.gate.read_bytes())
            subprocess.run([a.lean, "-o", "ZrTransportGate.olean", "ZrTransportGate.lean"],
                           cwd=lib, check=True, timeout=tb.SECONDS)
        for proof, expected in (("exact forbiddenCanary", "rejected"), ("trivial", "proved")):
            code = ("import Lean.Util.FoldConsts\nimport Lean.Elab.Command\ntheorem forbiddenCanary : True := trivial\n"
                    f"theorem {tb.ID} : True := by {proof}\n"
                    + AUDIT.replace("TARGET_NAME", "forbiddenCanary") + f"\n#print axioms {tb.ID}\n")
            observed = tb.check(a.lean, a.mathlib, code, True)
            if observed["state"] != expected or (expected == "rejected" and "masked declaration used" not in str(observed)):
                raise RuntimeError(f"Dependency audit canary failed: {observed}")
        for row in rows:
            if row["stage"] != "fresh_source":
                continue
            key = row["id"]
            for arm, result in row["arms"].items():
                if result["state"] != "proved":
                    continue
                spec = dict(prelude=f'import {"ZrTransportGate" if a.gate else "ZrTransportAuto"}\nimport Aesop\n'
                                    f'import Lean.Util.FoldConsts\nimport Lean.Elab.Command\nimport {row["module"]}\n'
                                    f'attribute [-instance] {key}', statement=f': type_of% @{key}')
                code = tb.render(spec, result["tactic"]).replace(
                    f"theorem {tb.ID} ", f"noncomputable def {tb.ID} ", 1)
                check = tb.check(a.lean, a.mathlib, code + AUDIT.replace("TARGET_NAME", key), True,
                                 include_success_messages=bool(a.gate))
                results.append(dict(id=key, arm=arm, **check))
                print(key, arm, check["state"], flush=True)
    tb.dump(a.out, dict(canaries="direct dependency rejected; independent proof accepted", rows=results))


if __name__ == "__main__":
    main()

"""Retest the gate on four known ungated-only wins, outside the holdout."""
import argparse
import json
import os
from pathlib import Path
import subprocess

from . import textbook_transfer as tb
from . import textbook_auto_statement_only as runner

RECEIPTS = (
    "experiments/textbook-auto-statement-only/results.json",
    "experiments/textbook-statement-replication/receipt.json",
)


def diagnostics():
    for file in RECEIPTS:
        for row in json.loads(Path(file).read_text())["rows"]:
            arms = row["arms"]
            if (row["stage"] == "fresh_source"
                and arms.get("automatic", {}).get("state") == "proved"
                and arms.get("native", {}).get("state") != "proved"):
                yield row


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("lean", "mathlib", "out"):
        p.add_argument("--"+name, type=Path, required=True)
    args = p.parse_args()
    import tempfile
    results = []
    with tempfile.TemporaryDirectory() as tmp:
        lib = Path(tmp)
        (lib/"ZrTransportAuto.lean").write_bytes(subprocess.check_output(
            ["git", "show", f"{runner.SELECTOR}:lean/ZrTransportAuto.lean"]))
        (lib/"ZrTransportGate.lean").write_bytes(Path("lean/ZrTransportGate.lean").read_bytes())
        os.environ["LEAN_PATH"] = str(lib) + os.pathsep + os.environ.get("LEAN_PATH", "")
        for module in ("ZrTransportAuto", "ZrTransportGate"):
            subprocess.run([args.lean, "-o", module+".olean", module+".lean"], cwd=lib,
                           check=True, timeout=tb.SECONDS)
        for row in diagnostics():
            key = row["id"]
            spec = dict(prelude=f'import ZrTransportGate\nimport Aesop\nimport {row["module"]}'
                                f'\nattribute [-instance] {key}', statement=f': type_of% @{key}')
            original = row["arms"]["automatic"]["tactic"]
            gated = original.replace("| zr_auto_transport", "| zr_gated_transport")
            result = dict(id=key,module=row["module"],arms={})
            for arm, tactic in (("automatic", original),("gated", gated)):
                code = tb.render(spec,tactic).replace(f"theorem {tb.ID} ",f"noncomputable def {tb.ID} ",1)
                check = tb.check(args.lean,args.mathlib,code,True,include_success_messages=True)
                result["arms"][arm] = check
            results.append(result)
            print(key,{k:v["state"] for k,v in result["arms"].items()},flush=True)
    tb.dump(args.out,dict(rows=results))


if __name__ == "__main__":
    main()

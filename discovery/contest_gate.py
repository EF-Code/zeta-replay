"""Run Lean core automation on a pinned miniF2F arithmetic subset."""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import shutil
import subprocess

from discovery import erdos_bench as audit, recursive as core, residual_pool, staged_gate, upstream_gate as prior

ROOT = Path(__file__).with_name("contest")
MANIFEST = ROOT / "source.json"
HEADER = prior.HEADER + 'local notation "ℕ" => Nat\nlocal notation "ℤ" => Int\n'
SOURCE = re.compile(r"^theorem (\w+)(.*?)\s*:= by\s*\n[ \t]+sorry\b", re.M | re.S)
NOT_CORE = re.compile(r"\b(?:Finset|Real|Set|Complex|Polynomial|Matrix|Multiset|NNReal|ZMod|"
                      r"IsLeast|IsGreatest|Irrational)\b|[∑∏ℝℚℂ‖√πΩ]")
BASELINE = ("intros; simp_all", "intros; omega", "intros; grind",
            "decide +kernel", "intros; exact? +grind")
POLICIES = ("direct", "decomposed", "retrieved")


def make(source):
    rows = []
    for match in SOURCE.finditer(source):
        name, statement = match.groups()
        if re.search(r"^theorem ", statement, re.M) or NOT_CORE.search(statement):
            continue
        tier = ("functional" if "→" in statement and re.search(r"\([^():]+ : [ℕℤ]\s*→", statement)
                else "number_theory" if re.search(r"[∣%]|gcd|lcm|Prime",statement)
                else "algebra_and_order")
        rows.append({"id":name,"statement":statement.strip(),"line":source.count("\n", 0, match.start())+1,
                     "tier":tier})
    return rows


def render(row, key, body="", prelude=""):
    head = HEADER + prelude + "\n"
    if not body:
        return head + f"axiom {key} {row['statement']}\n"
    return head + f"theorem {key} {row['statement']} := by\n  " + body.replace("\n","\n  ") + "\n"


def freeze(lean, row):
    ok, msg = prior.check(lean, render(row, "statement_only"), "statement_only", audit=False)
    if not ok:
        return {**row, "state":"not_elaborated", "error":msg}
    jobs = []
    for idx, script in enumerate(BASELINE):
        name = "base_" + row["id"] + "_" + str(idx)
        ok, msg = prior.check(lean, render(row,name,script),name)
        jobs.append({"tactic":script,"accepted":ok,"message":msg})
        if ok:
            break
    return {**row,"state":"baseline_proved" if ok else "residual","baseline":jobs}


def score_case(lean, row, lib):
    verdicts, proofs = {}, {}
    for arm in POLICIES:
        records = []
        for idx, script in enumerate(staged_gate.policy(arm)):
            name = f"{arm}_{row['id']}_{idx}"
            source = render(row,name,script,lib) + f"\n#print axioms {name}\n"
            ok,msg = staged_gate.check(lean,source,name)
            records.append({"tactic":script,"accepted":ok,"output":msg})
            if ok:
                proofs[name+".lean"] = source
                break
        verdicts[arm] = records
    print(row["id"], {a:t[-1]["accepted"] for a,t in verdicts.items()}, flush=True)
    return {"id":row["id"],"tier":row["tier"],"arms":verdicts},proofs


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean", default="lean")
    p.add_argument("--source",required=True,type=Path)
    p.add_argument("--out",required=True,type=Path)
    p.add_argument("--workers", default=6, type=int)
    a = p.parse_args()
    lean = shutil.which(a.lean)
    if not lean:
        p.error("Lean executable not found")
    lean = str(Path(lean).absolute())
    version = subprocess.check_output([lean,"--version"],text=True).strip()
    manifest = json.loads(MANIFEST.read_text())
    if manifest["lean_version"] not in version:
        p.error("Lean toolchain mismatch")
    raw = a.source.read_bytes()
    if residual_pool.digest(raw) != manifest["source_sha256"]:
        p.error("upstream source digest mismatch")
    if staged_gate.check(lean,HEADER+"theorem bad : False := by sorry\n#print axioms bad\n","bad")[0]:
        raise RuntimeError("admission canary failed")
    rows = make(raw.decode())
    a.out.mkdir(parents=True,exist_ok=False)
    with ThreadPoolExecutor(a.workers) as workers:
        screened = list(workers.map(lambda r: freeze(lean,r), rows))
    residual = [r for r in screened if r["state"] == "residual"]
    files = {tier:core.write(a.out,f"screen-{tier}.json",
                core.canonical([r for r in screened if r["tier"]==tier]))
                for tier in sorted({r["tier"] for r in screened})}
    gate = core.write(a.out,"residual.json",core.canonical({"ids":[r["id"] for r in residual],
             "baseline":BASELINE,"screens":files,"manifest_sha256":residual_pool.digest(MANIFEST.read_bytes())}))
    print("Frozen:",len(screened),"candidates,",len(residual),"residual",flush=True)
    lib = staged_gate.LIBRARY.read_text()
    with ThreadPoolExecutor(a.workers) as workers:
        results = list(workers.map(lambda r: score_case(lean,r,lib), residual))
    cases = [r for r,_ in results]
    certfiles = {}
    by_tier = {}
    from collections import Counter
    for tier in files:
        chosen = [r for r in screened if r["tier"]==tier]
        scored = [r for r in cases if r["tier"]==tier]
        by_tier[tier] = {"screened":dict(Counter(r["state"] for r in chosen)),
                        "scores":{a:sum(r["arms"][a][-1]["accepted"] for r in scored) for a in POLICIES}}
        core.write(a.out,f"eval-{tier}.json",core.canonical(scored))
        proofs = {k:v for r,pfs in results if r["tier"]==tier for k,v in pfs.items()}
        if proofs:
            certfiles[tier] = core.write(a.out,f"proofs-{tier}.json",core.canonical(proofs))
    core.write(a.out,"summary.json",core.canonical({"by_tier":by_tier,"lean":version,
             "residual":gate,"proofs":certfiles,"trained":False,"baseline_cap":len(BASELINE),
             "policy_cap":staged_gate.CAP,"timeout_seconds":audit.TIMEOUT,"heartbeats":150000}))

if __name__ == "__main__":
    main()

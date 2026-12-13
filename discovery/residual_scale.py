"""Freeze the baseline residual before scoring the unchanged staged retriever."""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import shutil
import subprocess

from discovery import recursive as core, residual_pool as pool, staged_gate as staged, upstream_gate as prior

ROOT = Path(__file__).with_name("scale_residual")
POLICIES = ("direct", "decomposed", "retrieved")


def screen(lean, row):
    name = "src_" + row["id"]
    ok, detail = prior.check(lean, prior.render(row, row["reference"], name), name, audit=False)
    result = {k:v for k,v in row.items() if k != "reference"}
    if not ok:
        return {**result, "state":"excluded", "reference_error":detail, "baseline":[]}
    attempts = []
    for i, tactic in enumerate(prior.SHARED):
        key = f"baseline_{row['id']}_{i}"
        passed, msg = prior.check(lean, prior.render(row, "  " + tactic, key), key)
        attempts.append({"tactic":tactic, "accepted":passed, "message":msg})
        if passed:
            break
    return {**result, "state":"baseline_pass" if passed else "residual", "baseline":attempts}


def compare(lean, row, library):
    arms, certs = {}, {}
    for arm in POLICIES:
        attempts = []
        for i, tactic in enumerate(staged.policy(arm)):
            name = f"scale_{row['id']}_{arm}_{i}"
            code = prior.render(row, "  " + tactic, name)
            code = code.replace(prior.HEADER, prior.HEADER + library + "\n", 1)
            code += f"\n#print axioms {name}\n"
            ok, detail = staged.check(lean, code, name)
            attempts.append({"tactic":tactic, "accepted":ok, "output":detail})
            if ok:
                certs[name + ".lean"] = code
                break
        arms[arm] = {"solved":ok, "attempts":attempts}
    print(row["id"], {arm:info["solved"] for arm,info in arms.items()}, flush=True)
    return {"id":row["id"],"family":row["family"],"arms":arms}, certs


def select_residual(rows):
    return [row for row in rows if row["state"] == "residual"]


def summarize(rows, records):
    compared = {r["id"]:r["arms"] for r in records}
    report = {}
    for family in sorted({r["family"] for r in rows}) + ["all"]:
        group = [r for r in rows if family == "all" or r["family"] == family]
        residual = select_residual(group)
        rest = {"selected":len(group), "eligible":sum(x["state"] != "excluded" for x in group),
                "baseline_pass":sum(x["state"] == "baseline_pass" for x in group),
                "residual":len(residual)}
        rest["wins"] = {arm:sum(compared[r["id"]][arm]["solved"] for r in residual) for arm in POLICIES}
        rest["paired"] = {arm:{
            "wins":sum(compared[r["id"]]["retrieved"]["solved"] and not compared[r["id"]][arm]["solved"] for r in residual),
            "losses":sum(compared[r["id"]][arm]["solved"] and not compared[r["id"]]["retrieved"]["solved"] for r in residual),
        } for arm in POLICIES if arm != "retrieved"}
        report[family] = rest
    return report


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean", default="lean")
    p.add_argument("--sources", required=True, type=Path)
    p.add_argument("--out", required=True, type=Path)
    p.add_argument("--workers", type=int, default=6)
    p.add_argument("--pool", type=Path, default=ROOT / "pool.json")
    a = p.parse_args()
    lean = shutil.which(a.lean)
    if not lean:
        p.error("Lean executable not found")
    lean = str(Path(lean).absolute())
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    manifest = a.pool
    definition = json.loads(manifest.read_text())
    if definition["revision"] not in version:
        p.error("Lean toolchain differs from the frozen revision")
    library = staged.LIBRARY.read_text()
    bad = prior.HEADER + library + "\ntheorem bad : False := by sorry\n#print axioms bad\n"
    if staged.check(lean, bad, "bad")[0]:
        raise RuntimeError("admission canary accepted")
    a.out.mkdir(parents=True, exist_ok=False)
    rows = list(pool.load(a.sources, definition))
    with ThreadPoolExecutor(max_workers=a.workers) as jobs:
        screened = list(jobs.map(lambda row: screen(lean, row), rows))
    residual = select_residual(screened)
    ids = [r["id"] for r in residual]
    print("Frozen before evaluation:", len(screened), len(residual), flush=True)
    screening_files = {}
    for family in sorted({r["family"] for r in screened}):
        screening_files[family] = core.write(a.out, f"screen-{family}.json",
                       core.canonical([r for r in screened if r["family"] == family]))
    pre = core.write(a.out, "residual.json", core.canonical({
        "ids":ids, "screening":screening_files, "pool_sha256":pool.digest(manifest.read_bytes()),
        "baseline":prior.SHARED, "proof_timeout_seconds":prior.gate.TIMEOUT,
        "heartbeats":150000, "lean":version,
    }))
    with ThreadPoolExecutor(max_workers=a.workers) as jobs:
        scored = list(jobs.map(lambda row: compare(lean, row, library), residual))
    records = [r for r,_ in scored]
    weights = {k:v for _,cs in scored for k,v in cs.items()}
    proof_refs = {}
    score_refs = {}
    for family in sorted({r["family"] for r in records}):
        group = [r for r in records if r["family"] == family]
        score_refs[family] = core.write(a.out, f"evaluate-{family}.json", core.canonical(group))
        group_proofs = {k:v for k,v in weights.items() if any(k.startswith("scale_"+r["id"]+"_") for r in group)}
        if group_proofs:
            proof_refs[family] = core.write(a.out, f"proofs-{family}.json", core.canonical(group_proofs))
    core.write(a.out, "summary.json", core.canonical({
        "results":summarize(screened, records), "toolchain":version, "residual_snapshot":pre,
        "evaluations":score_refs, "certificates":proof_refs, "trained":False, "policy_cap":staged.CAP,
        "frozen_policy_sha256":pool.digest(Path(staged.__file__).read_bytes()),
        "frozen_retriever_sha256":pool.digest(staged.LIBRARY.read_bytes()),
    }))


if __name__ == "__main__":
    main()

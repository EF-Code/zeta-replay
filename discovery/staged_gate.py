"""Test staged goal transformations and automatic library retrieval."""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from discovery import erdos_bench as audit, recursive as core, upstream_gate as prior

ROOT = Path(__file__).with_name("staged")
MANIFEST = ROOT / "fixtures.json"
LIBRARY = ROOT / "Retrieve.lean"
ENCODINGS = ("simp only [bitvec_to_nat] at *", "ext i", "skip")
DIRECT = ("skip", "simp_all", "try omega")
FINISH = "(first | exact? +grind | (split <;> exact? +grind))"
CAP = 3
CONTROLS = (
    {"id": "reverse_shift_false", "statement": "(x : BitVec 8) (n : Nat) : x ≤ x >>> n",
     "witness": ": ¬ ((1 : BitVec 8) ≤ (1 : BitVec 8) >>> (1 : Nat))"},
    {"id": "sign_fill_false", "statement": "(n : Nat) : (BitVec.allOnes 8).sshiftRight n = 0",
     "witness": ": (BitVec.allOnes 8).sshiftRight 1 ≠ 0"},
)


def policy(name):
    stages = DIRECT if name == "direct" else ENCODINGS
    retrieve = "zr_retrieve 2 <;> zr_retrieve 2 <;> " if name == "retrieved" else ""
    return tuple(f"intros; ({stage}) <;> {retrieve}{FINISH}" for stage in stages)


def check(lean, code, name):
    with tempfile.TemporaryDirectory(prefix="zeta-staged-") as d:
        f = Path(d) / "Attempt.lean"
        f.write_text(code, encoding="utf-8")
        try:
            proc = subprocess.run([lean, str(f)], cwd=d, text=True, capture_output=True,
                                  timeout=audit.TIMEOUT)
        except subprocess.TimeoutExpired:
            return False, "wall timeout"
    out = (proc.stdout + proc.stderr).replace(str(f), "Attempt.lean").strip()
    ok = proc.returncode == 0 and not proc.stderr and audit.accept_output(re.sub(r",\s+", ", ", out), name)
    return ok, out[:1800]


def run_case(lean, row, lib, controls=False):
    key = "p_" + row["id"]
    if not controls:
        ok, detail = prior.check(lean, prior.render(row, row["reference"], key), key, audit=False)
        if not ok:
            raise RuntimeError(f"source proof did not elaborate on {row['id']}: {detail}")
    case = {k: v for k, v in row.items() if k not in ("reference", "witness")}
    shared = []
    for i, tactic in enumerate(prior.SHARED):
        name = f"{key}_base_{i}"
        ok, msg = prior.check(lean, prior.render(row, "  " + tactic, name), name)
        shared.append({"script": tactic, "accepted": ok, "message": msg})
        if ok:
            break
    case.update(shared=shared, in_residual=not shared[-1]["accepted"], arms={})
    certs = {}
    if case["in_residual"] or controls:
        for arm in ("direct", "decomposed", "retrieved"):
            attempts = []
            for idx, script in enumerate(policy(arm)):
                name = f"{key}_{arm}_{idx}"
                code = prior.render(row, "  " + script, name)
                code = code.replace(prior.HEADER, prior.HEADER + lib + "\n", 1)
                code += f"\n#print axioms {name}\n"
                ok, msg = check(lean, code, name)
                attempts.append({"script": script, "accepted": ok, "output": msg})
                if ok:
                    certs[name + ".lean"] = code
                    break
            case["arms"][arm] = {"attempts": attempts, "solved": ok}
    if controls:
        if any(i["accepted"] for i in shared) or any(a["solved"] for a in case["arms"].values()):
            raise RuntimeError(f"false control was accepted: {row['id']}")
        witness_name = key + "_witness"
        witness = prior.render({"statement": row["witness"], "context": ""}, "  decide", witness_name)
        witness += f"\n#print axioms {witness_name}\n"
        if not check(lean, witness, witness_name)[0]:
            raise RuntimeError("false control witness failed")
        certs[witness_name + ".lean"] = witness
    print(row["id"], case["in_residual"], {a:b["solved"] for a,b in case["arms"].items()}, flush=True)
    return case, certs


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean", default="lean")
    p.add_argument("--sources", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True)
    a = p.parse_args()
    lean = shutil.which(a.lean)
    if not lean:
        p.error("Lean executable not found")
    lean = str(Path(lean).absolute())
    version = subprocess.check_output([lean, "--version"], text=True)
    manifest = json.loads(MANIFEST.read_text())
    if manifest["revision"] not in version:
        p.error("Lean toolchain differs from the frozen revision")
    lib = LIBRARY.read_text()
    code = prior.HEADER + lib + "\ntheorem zr_canary : False := by sorry\n#print axioms zr_canary\n"
    if check(lean, code, "zr_canary")[0]:
        raise RuntimeError("admission canary was accepted")
    targets = list(prior.ingest(a.sources, manifest))
    parts = {row["id"]: row["partition"] for src in manifest["sources"] for row in src["goals"]}
    for target in targets:
        target["partition"] = parts[target["id"]]
    cases = targets + [dict(r, context="", partition="false_control") for r in CONTROLS]
    with ThreadPoolExecutor(max_workers=3) as pool:
        results = list(pool.map(lambda row: run_case(lean, row, lib, row["partition"] == "false_control"), cases))
    records = [item for item, _ in results]
    proofs = {name: code for _, batch in results for name, code in batch.items()}
    a.out.mkdir(parents=True, exist_ok=False)
    artifact = core.write(a.out, "certificates.json", core.canonical(proofs))
    scores = {}
    for partition in ("legacy", "new", "false_control"):
        selected = [c for c in records if c["partition"] == partition]
        residual = [c for c in selected if c["in_residual"]]
        scores[partition] = {"count": len(selected), "residual": len(residual),
                             "solved": {arm:sum(c["arms"][arm]["solved"] for c in residual)
                                        for arm in ("direct", "decomposed", "retrieved")}}
    core.write(a.out, "run.json", core.canonical({
        "lean":version.strip(), "scores":scores, "cases":records, "certificate":artifact,
        "shared_cap":len(prior.SHARED), "residual_cap":CAP, "timeout_seconds":audit.TIMEOUT,
        "heartbeats":150000, "train":False,
        "input_sha256":{p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in (MANIFEST, LIBRARY, Path(__file__))},
    }))


if __name__ == "__main__":
    main()

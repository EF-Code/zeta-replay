"""Match bounded Lean tactic portfolios on source-pinned upstream tests."""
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

from discovery import erdos_bench as gate, recursive as core, run

MANIFEST = Path(__file__).with_name("upstream") / "fixtures.json"
HEADER = """import Lean
import Std.Tactic.BVDecide
set_option maxHeartbeats 150000
set_option linter.unusedVariables false
"""
SHARED = ("intros; simp_all", "intros; omega", "intros; grind")
LAST = {
    "basic": "rfl",
    "premise": "intros; exact? +grind",
    "ac": "intros; ac_rfl",
    "bitvector": "intros; bv_decide",
    "cast": "intros; norm_cast <;> assumption",
}


def choose(statement):
    """Choose one built-in specialist using the statement, not its source ID."""
    if re.search(r"<<<|>>>|sshiftRight|extractLsb", statement):
        return "bitvector"
    if ": Int)" in statement:
        return "cast"
    if re.search(r"\bfun\b|\bmax\b| \* | \^\^\^ | ∨ ", statement):
        return "ac"
    return "premise"


def ingest(root, manifest):
    for src in manifest["sources"]:
        data = (root / src["path"]).read_bytes()
        if hashlib.sha256(data).hexdigest() != src["sha256"]:
            raise ValueError(f"source digest mismatch: {src['path']}")
        text = data.decode().splitlines()
        pre = src["prelude_lines"]
        context = "\n".join(text[pre[0]-1:pre[1]]) + "\n" if pre else ""
        for row in src["goals"]:
            a, b = row["lines"]
            excerpt = "\n".join(text[a-1:b])
            s = re.sub(r"^(example|theorem [^\s:]+)\s*", "", excerpt, count=1)
            stat, ref = re.split(r"\s*:= by\b", s, maxsplit=1)
            yield {**row, "path": src["path"], "family": src["family"],
                   "context": context, "statement": stat.strip(),
                   "reference": ref[1:] if ref.startswith("\n") else "  " + ref.lstrip()}


def render(row, script, key):
    return HEADER + row["context"] + f"\ntheorem {key} {row['statement']} := by\n" + script + "\n"


def check(lean, code, key, *, audit=True):
    with tempfile.TemporaryDirectory(prefix="zr-upstream-") as d:
        path = Path(d) / "Attempt.lean"
        path.write_text(code + f"\n#print axioms {key}\n", encoding="utf-8")
        try:
            r = subprocess.run([lean, str(path)], cwd=d, text=True, capture_output=True, timeout=gate.TIMEOUT)
        except subprocess.TimeoutExpired:
            return False, "wall timeout"
    out = (r.stdout + r.stderr).replace(str(path), "Attempt.lean").strip()
    compiled = r.returncode == 0 and not r.stderr and not re.search(r"\b(?:error|warning):", out)
    normalized = re.sub(r",\s+", ", ", out)
    ok = compiled and (not audit or gate.accept_output(normalized, key))
    return ok, "accepted" if ok else out[:600]


def trial(lean, row):
    key = "proof_" + row["id"]
    ref = render(row, row["reference"], key)
    okay, detail = check(lean, ref, key, audit=False)
    if not okay:
        raise RuntimeError(f"upstream proof failed on {row['id']}: {detail}")
    common, extra, certs = [], {}, {}
    def attempt(script, label):
        unique = f"{key}_{label}"
        code = render(row, "  " + script, unique)
        passed, message = check(lean, code, unique)
        if passed:
            certs[unique] = code + f"\n#print axioms {unique}\n"
        return {"tactic": script, "accepted": passed, "message": message}
    for i, s in enumerate(SHARED, 1):
        common.append(attempt(s, f"common_{i}"))
        if common[-1]["accepted"]:
            break
    common_ok = common[-1]["accepted"]
    routed = choose(row["statement"])
    if not common_ok:
        extra = {policy: attempt(script, policy) for policy, script in LAST.items()}
    status = {arm: common_ok or extra[arm]["accepted"] for arm in LAST}
    status["routed"] = status[routed]
    print(row["id"], common_ok, routed, status["routed"], flush=True)
    return ({k:v for k,v in row.items() if k != "reference"} |
            {"reference_elaborated": True, "shared_attempts": common, "shared_solved": common_ok,
             "extra": extra, "routed_slot": routed, "solved": status}), certs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--sources", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    executable = shutil.which(args.lean)
    if not executable:
        parser.error("Lean executable not found")
    lean = str(Path(executable).absolute())
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    manifest = json.loads(MANIFEST.read_text())
    if not re.search(rf"\bversion {re.escape(run.VERSION)},", version) or manifest["revision"] not in version:
        parser.error("Lean toolchain differs from the frozen revision")
    for name, statement, proof, want in [("ok", ": True", "  trivial", True), ("bad", ": False", "  sorry", False)]:
        if check(lean, render({"context":"","statement":statement}, proof, name), name)[0] != want:
            raise RuntimeError("proof gate failed its canary")
    rows = list(ingest(args.sources, manifest))
    with ThreadPoolExecutor(max_workers=3) as pool:
        results = list(pool.map(lambda row: trial(lean, row), rows))
    cases = [row for row, _ in results]
    out = args.out
    out.mkdir(parents=True, exist_ok=False)
    (out / "certificates").mkdir()
    for _, certs in results:
        for key, cert in certs.items():
            core.write(out / "certificates", key + ".lean", cert.encode())
    summary = {policy: {
        "total_solved": sum(c["solved"][policy] for c in cases),
        "rescued": sum(not c["shared_solved"] and c["solved"][policy] for c in cases),
    } for policy in (*LAST, "routed")}
    core.write(out, "run.json", core.canonical({
        "lean":version, "case_count":len(cases), "shared_solved":sum(c["shared_solved"] for c in cases),
        "summary":summary, "cases":cases, "attempt_cap":4, "timeout_seconds":gate.TIMEOUT,
        "heartbeats":150000, "manifest_sha256": hashlib.sha256(MANIFEST.read_bytes()).hexdigest(),
        "implementation_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "trained":False,
    }))


if __name__ == "__main__":
    main()

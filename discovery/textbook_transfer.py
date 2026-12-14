"""Screen corrected ProofNet statements and run single-lemma interventions."""
from __future__ import annotations

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile

REV = "57c4e00534b242138713909050dcaf2162e34c4b"
MODULES = (
    "Mathlib.GroupTheory.SpecificGroups.Cyclic",
    "Mathlib.RingTheory.Ideal.Operations",
    "Mathlib.LinearAlgebra.FiniteDimensional.Basic",
    "Mathlib.LinearAlgebra.Matrix.ToLin",
    "Mathlib.Topology.Separation.Basic",
    "Mathlib.Topology.MetricSpace.Basic",
    "Mathlib.Analysis.SpecificLimits.Basic",
    "Mathlib.Analysis.SpecialFunctions.Pow.Real",
    "Mathlib.NumberTheory.Zsqrtd.Basic",
    "Mathlib.Algebra.Polynomial.Basic",
    "Mathlib.Tactic.Linarith",
    "Mathlib.Tactic.Ring",
    "Mathlib.Tactic.NormNum",
    "Mathlib.Tactic.Convert",
    "Mathlib.GroupTheory.Sylow",
    "Mathlib.NumberTheory.Zsqrtd.GaussianInt",
    "Mathlib.LinearAlgebra.Eigenspace.Basic",
    "Mathlib.Analysis.InnerProductSpace.Basic",
    "Mathlib.Topology.Instances.Real.Lemmas",
    "Mathlib.Topology.Connected.Basic",
    "Mathlib.Topology.Order.OrderClosed",
    "Mathlib.Topology.Bases",
    "Mathlib.Analysis.Calculus.Deriv.Basic",
    "Mathlib.Data.Complex.Basic",
    "Mathlib.Data.ZMod.Basic",
    "Mathlib.Algebra.Polynomial.Roots",
    "Mathlib.RingTheory.Ideal.Basic",
)
IMPORTS = "\n".join(f"import {m}" for m in MODULES)
FAMILIES = ("Artin", "Axler", "Dummit", "Herstein", "Munkres", "Rudin")
SALT = "zeta-textbook-transfer-v1"
COUNT = 6
HEARTBEATS = 250000
SECONDS = 50
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}
ID = "zr_textbook_test"
DECL = re.compile(r"(?m)^theorem\s+(\w+)")
BODY = re.compile(r":=\s*(?:by\s*)?sorry\s*\Z")
COMMENTS = re.compile(r"/-.*?-/", re.S)
NAME = re.compile(r"[\w'.]+\Z")
BASELINE = """first
  | (intros; simp_all; done)
  | (intros; omega; done)
  | (intros; grind; done)
  | (intros; exact? +grind; done)
  | (decide +kernel; done)"""
APPLY = """first
  | (intros; {hint}assumption; done)
  | (intros; {hint}solve_by_elim; done)
  | (intros; {hint}aesop; done)
  | (intros; {hint}grind; done)"""


def digest(data):
    return hashlib.sha256(data).hexdigest()


def dump(path, value):
    path.write_text(json.dumps(value, indent=2, ensure_ascii=False, sort_keys=True) + "\n")


def source(root, *, salt=SALT, count=COUNT):
    rev = subprocess.check_output(["git", "-C", str(root), "rev-parse", "HEAD"], text=True).strip()
    if rev != REV:
        raise ValueError(f"expected ProofNet-Verified {REV}, got {rev}")
    rows = []
    for path in sorted((root / "proofnet-verified-latest").glob("proofnet-*.lean")):
        raw = path.read_bytes()
        clean = COMMENTS.sub("", raw.decode())
        decl = list(DECL.finditer(clean))
        body = BODY.search(clean)
        if len(decl) != 1 or body is None:
            continue  # Only the supported standalone statement shape is eligible.
        match = decl[0]
        family = match[1].split("_")[0]
        if family not in FAMILIES:
            continue
        before = clean[:match.start()].strip()
        stmt = clean[match.end():body.start()].strip()
        allowed_command = re.compile(r"^(import |open |noncomputable |local notation |set_option |def |abbrev |variable |section|end|attribute |\| )")
        if (any(line.strip() and not line[0].isspace() and not allowed_command.match(line)
                for line in before.splitlines()) or re.search(r"\b(sorry|admit|axiom|example|theorem|macro|elab)\b", before)):
            continue  # Unsupported source wrapper; no proof search has been attempted.
        before = before.replace("import Mathlib\n", IMPORTS + "\n") if before != "import Mathlib" else IMPORTS
        if ":=" in stmt or re.search(r"\b(sorry|admit|axiom)\b", stmt):
            continue  # Do not extract from source with a nested proof body.
        rows.append(dict(case=path.stem, name=match[1], family=family,
                         sha256=digest(raw), prelude=before, statement=stmt))
    return [r for family in FAMILIES for r in sorted(
        (r for r in rows if r["family"] == family),
        key=lambda x: digest(f"{salt}:{x['case']}".encode()))[:count]]


def render(row, proof, *, heartbeats=HEARTBEATS):
    head = row["prelude"] + f"\nset_option maxHeartbeats {heartbeats}\n"
    if proof is None:
        # Separate process only. Never present as a local fact to any proof arm.
        return head + f"axiom {ID} {row['statement']}\n"
    return head + f"theorem {ID} {row['statement']} := by\n" + "\n".join(
        "  " + line for line in proof.splitlines()) + f"\n#print axioms {ID}\n"


def check(lean, root, contents, audited, *, seconds=SECONDS, include_messages=False):
    with tempfile.TemporaryDirectory() as work:
        f = Path(work) / "Check.lean"
        f.write_text(contents)
        try:
            proc = subprocess.run([lean, "--json", str(f)], cwd=root,
                                  capture_output=True, text=True, timeout=seconds)
        except subprocess.TimeoutExpired:
            return {"state": "timeout"}
    messages = []
    for line in (proc.stdout + "\n" + proc.stderr).splitlines():
        if not line.strip():
            continue
        try:
            msg = json.loads(line)
            messages.append([msg.get("severity", ""), msg.get("data", "")])
        except json.JSONDecodeError:
            messages.append(["process", line])
    joined = "\n".join(data for _, data in messages)
    if re.search(r"maximum (number of )?heartbeats|maxHeartbeats", joined, re.I):
        return {"state": "budget", "messages": messages}
    if proc.returncode:
        return {"state": "rejected", "messages": messages}
    if not audited:
        return {"state": "elaborated"}
    deps = re.search(rf"'{ID}' depends on axioms: \[([^\]]*)\]", joined)
    axioms = set(x.strip() for x in deps[1].split(",") if x.strip()) if deps else set()
    if (not deps and f"'{ID}' does not depend on any axioms" not in joined
            or not axioms <= ALLOWED or re.search(r"\bsorry(?:Ax)?\b", joined)):
        return {"state": "audit_rejected", "messages": messages}
    result = {"state": "proved", "axioms": sorted(axioms)}
    if include_messages:
        result["messages"] = messages
    return result


def applications(name=""):
    if name and not NAME.fullmatch(name):
        raise ValueError(f"not a declaration name: {name}")
    return APPLY.format(hint=f"have zr_given := @{name}; " if name else "")


def directed(name):
    if not NAME.fullmatch(name):
        raise ValueError(f"not a declaration name: {name}")
    return f"""first
  | (intros; apply {name} <;> first | assumption | solve_by_elim; done)
  | (intros; simp_all only [{name}]; done)
  | (intros; grind [{name}]; done)"""


FORWARD_SOURCE = Path(__file__).resolve().parents[1] / "lean" / "ForwardApply.lean"
FORWARD_CLOSE = """first
  | (assumption; done)
  | (solve_by_elim; done)
  | (intros; simp_all; done)
  | (grind; done)"""


def forward(name):
    """Specialize one supplied lemma, then test a bounded set of eliminations."""
    if not NAME.fullmatch(name):
        raise ValueError(f"not a declaration name: {name}")
    finish = FORWARD_CLOSE.replace("\n", "\n        ")
    choices = (
        "exact zr_fact",
        "apply zr_fact",
        "apply zr_fact.mp",
        "apply zr_fact.mpr",
        "rw [zr_fact]",
        "rw [← zr_fact]",
        "rcases zr_fact with ⟨zr_left, zr_right⟩",
        "rcases zr_fact with ⟨zr_left, zr_right⟩; refine ⟨zr_left, ?_⟩",
        "rcases zr_fact with ⟨zr_witness, zr_property, zr_unique⟩",
        "rcases zr_fact with ⟨zr_witness, zr_property, zr_unique⟩; refine ⟨zr_witness, ?_⟩",
    )
    lines = ["first"]
    for index in range(4):
        lines.extend(("  | intros", f"    zr_forward {name} as zr_fact candidate {index}",
                      "    first"))
        for action in choices:
            lines.append(f"      | {action}")
            if action != "exact zr_fact":
                lines.append(f"        all_goals ({finish})")
            lines.append("        done")
    return "\n".join(lines)


def render_forward(row, name, *, heartbeats=HEARTBEATS):
    """Inline the tactic in each isolated Lean subprocess without a cache."""
    imported, body = FORWARD_SOURCE.read_text().split("\n", 1)
    prelude = imported + "\n" + row["prelude"] + "\n" + body
    if re.search(r"(?m)^import Mathlib(?:\.|\s|$)", row["prelude"]):
        prelude += "\nset_option linter.unusedTactic false\nset_option linter.unreachableTactic false\n"
    return render({**row, "prelude": prelude}, forward(name), heartbeats=heartbeats)


def reuse_cohort(expected, recorded):
    """Attach published screening states only to exact pinned source rows."""
    if [r["case"] for r in recorded] != list(expected):
        raise ValueError("recorded cohort does not match the pinned source order")
    out = []
    for row in recorded:
        src = expected[row["case"]]
        if row["source_sha256"] != src["sha256"]:
            raise ValueError(f"recorded cohort source drift: {row['case']}")
        b, e = row["baseline"], row["elaboration"]
        if e == "elaborated" and b in {"proved", "rejected", "budget", "timeout", "audit_rejected"}:
            baseline = {"state": b}
        elif e in {"rejected", "budget", "timeout"} and b is None:
            baseline = None
        else:
            raise ValueError(f"inconsistent screening states: {row['case']}")
        out.append({**src, "baseline": baseline, "elaboration": {"state": e}})
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", required=True)
    parser.add_argument("--proofnet", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--workers", type=int, default=4)
    parser.add_argument("--hints", type=Path)
    parser.add_argument("--reuse-cohort", type=Path, help="reuse recorded screening states from a pinned cohort")
    parser.add_argument("--forward", action="store_true", help="compare bounded forward application on the frozen hints")
    a = parser.parse_args()
    if a.reuse_cohort is not None and a.hints is None:
        parser.error("--reuse-cohort requires --hints")
    root, out = a.proofnet.resolve(), a.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    if a.hints is None:
        cases = source(root)
        if len(cases) != len(FAMILIES) * COUNT:
            raise ValueError("incomplete stratified cohort")
        head = {"prelude": IMPORTS, "statement": ": False"}
        if check(a.lean, root, render(head, "sorry"), True)["state"] != "audit_rejected":
            raise RuntimeError("admission canary failed")
        head["statement"] = ": True"
        if check(a.lean, root, render(head, "trivial"), True)["state"] != "proved":
            raise RuntimeError("positive kernel canary failed")
        def screen(case):
            e = check(a.lean, root, render(case, None), False)
            baseline = check(a.lean, root, render(case, BASELINE), True) if e["state"] == "elaborated" else None
            print(case["case"], case["family"], e["state"], baseline and baseline["state"], flush=True)
            return {**case, "elaboration": e, "baseline": baseline}
        with ThreadPoolExecutor(a.workers) as pool:
            rows = list(pool.map(screen, cases))
        dump(out / "screen.json", rows)
        print(Counter((r["baseline"] or r["elaboration"])["state"] for r in rows))
    else:
        expected = {r["case"]:r for r in source(root)}
        screen_path = out / "screen.json"
        if a.reuse_cohort is not None:
            rows = reuse_cohort(expected, json.loads(a.reuse_cohort.read_text()))
            dump(screen_path, rows)
        else:
            rows = json.loads(screen_path.read_text())
        if [r["case"] for r in rows] != list(expected):
            raise ValueError("screen does not contain the exact frozen cohort in order")
        hints = json.loads(a.hints.read_text())
        residual = [r for r in rows if (r["baseline"] or {}).get("state") in ("rejected", "budget", "timeout")]
        if not set(hints) <= {r["case"] for r in residual}:
            raise ValueError("hint manifest refers to non-residual cases")
        def score(row):
            case = row["case"]
            ref = expected[case]
            if any(row[k] != v for k, v in ref.items()):
                raise ValueError(f"source drift: {case}")
            hint = hints.get(case, {}).get("lemma", "")
            scripts = {"ordinary":applications()}
            if hint:
                scripts["irrelevant"] = applications("Bool.not_not")
                scripts["given"] = applications(hint)
                scripts["directed"] = directed(hint)
            records = {}
            available = check(a.lean, root, row["prelude"] + f"\n#check {hint}\n", False) if hint else None
            if hint and a.forward:
                scripts["forward"] = None
            for arm, tactic in scripts.items():
                src = render_forward(row, hint) if arm == "forward" else render(row, tactic)
                if arm in ("given", "directed", "forward"):
                    if available["state"] != "elaborated":
                        records[arm] = {"state": "hint_unavailable", "details": available}
                        continue
                verdict = check(a.lean, root, src, True)
                if verdict["state"] == "proved":
                    verdict["certificate"] = src
                records[arm] = verdict
            print(case, {k:v["state"] for k,v in records.items()}, flush=True)
            return dict(case=case, family=row["family"], hint=hints.get(case), arms=records)
        with ThreadPoolExecutor(a.workers) as pool:
            trials = list(pool.map(score, (r for r in residual if r["case"] in hints)))
        dump(out / "trials.json", {"source_revision":REV, "screen_sha256":digest(screen_path.read_bytes()),
                                  "hints_sha256":digest(a.hints.read_bytes()), "trials":trials})


if __name__ == "__main__":
    main()

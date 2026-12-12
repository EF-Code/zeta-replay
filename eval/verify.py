"""Prepare frozen goal-state prompts and check generated proofs with Lean 4.36.0."""
import argparse
import json
import re
import subprocess
import tempfile
from collections import Counter
from itertools import product
from pathlib import Path

ROOT = Path(__file__).resolve().parent
CONTEXT = (ROOT / "gridpaths_context.lean").read_text()
GOALS = json.loads((ROOT / "goals.json").read_text())
ARMS = ("base", "adapter")
SEEDS = (0, 1729, 2718)

# Plain tactic text only, no generated strings, commands, comments, imports,
# attributes, macros, meta commands, elaborators, or tactic extensions.
REJECT = re.compile(
    r"\bsorry\b|\badmit\b|\bsorryAx\b|\bunsafe\b|\bset_option\b|"
    r"\b(run_\w+|eval|elab|macro|syntax|initialize|exact_mod_cast|"
    r"native_decide|eval_tactic|trace_state)\b|\b(Lean|IO|System)\b|"
    r"[#\"\x27`]|--|/-"
)
TACTIC = re.compile(
    r"(?:intro[s]?|rintro|rfl|simp(?:_all)?|simpa|exact|apply|refine|"
    r"rw|rwa|rewrite|cases|induction|case|next|have|let|show|"
    r"change|constructor|trivial|assumption|decide|omega|grind|"
    r"solve_by_elim|first|repeat|all_goals|any_goals|try|"
    r"contradiction|exfalso|subst|rename_i|generalize|calc)\b"
)
STD_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}


def candidate(text):
    text = text.strip()
    fence = re.fullmatch(r"```(?:lean4?|Lean)?\n(.*?)\n```", text, re.DOTALL)
    if fence:
        text = fence[1].strip()
    if not text or len(text) > 4096 or REJECT.search(text):
        return None
    if any(ord(c) < 32 and c != "\n" for c in text):
        return None
    return text if TACTIC.match(text) else None


def lean_run(lean, goal, body):
    source = (
        CONTEXT + "\nopen ZetaProbe ZetaProbe.Step\n"
        "set_option maxHeartbeats 100000\n"
        "set_option linter.unusedSimpArgs false\n"
        "set_option warningAsError true\n"
        "theorem zetaCandidate : " + goal["statement"] + " := by\n  "
        + goal["intro"] + "\n  " + body.replace("\n", "\n  ")
        + "\n#print axioms zetaCandidate\n"
    )
    with tempfile.TemporaryDirectory(prefix="zeta-lean-") as temp:
        path = Path(temp) / "Candidate.lean"
        path.write_text(source)
        try:
            p = subprocess.run([lean, str(path)], text=True, capture_output=True, timeout=20, cwd=temp)
            return p.returncode, p.stdout + p.stderr
        except subprocess.TimeoutExpired:
            return -1, "checker timeout"


def accepted(code, out):
    if code:
        return False
    if "'zetaCandidate' does not depend on any axioms" in out:
        return True
    m = re.search(r"'zetaCandidate' depends on axioms: \[([^\]]*)\]", out)
    return bool(m and set(m[1].split(", ")).issubset(STD_AXIOMS))


def prepare(lean, output):
    prompts = []
    for g in GOALS:
        result = lean_run(lean, g, g["proof"])
        if not accepted(*result):
            raise RuntimeError((g["id"], result))
        code, out = lean_run(lean, g, "trace_state\n" + g["proof"])
        m = re.search(r"(?ms)^(.*?)\n'zetaCandidate'", out)
        if not (accepted(code, out) and m and "⊢" in m[1]):
            raise RuntimeError((g["id"], out))
        prompts.append({k:g[k] for k in ("id","tier","family")} | {
            "prompt": f"Lean 4 goal state:\n{m[1].strip()}\n\nNext tactic:\n"})
    for proof in ("sorry", "exact (by admit)", "exact (by run_tac pure ())",
                  "rfl\n#eval 2", "rfl /- nested -/", ""):
        assert candidate(proof) is None
    for proof in ("sorry", "exact (by admit)", "definitely_not_a_tactic"):
        assert not accepted(*lean_run(lean, GOALS[0], proof))
    assert accepted(*lean_run(lean, GOALS[0], "rfl"))
    Path(output).write_text(json.dumps(prompts, ensure_ascii=False, indent=2) + "\n")
    print(f"Checked {len(prompts)} reference proofs and froze {len(prompts)} prompts.")


def score(lean, generation, destination):
    rows = json.loads(Path(generation).read_text())
    expected = set(product((g["id"] for g in GOALS), ARMS, SEEDS))
    observed = {(r["id"], r["arm"], r["seed"]) for r in rows}
    if len(rows) != len(expected) or observed != expected:
        raise ValueError("incomplete or unmatched generation")
    by_id = {g["id"]: g for g in GOALS}
    passed = set()
    for row in rows:
        script = candidate(row["completion"])
        code, out = lean_run(lean, by_id[row["id"]], script) if script else (-1,"format rejected")
        row["accepted"] = accepted(code, out)
        row["reason"] = "accepted" if row["accepted"] else (
            "format rejected" if not script else "checker timeout" if code == -1 else "not accepted by Lean")
        if row["accepted"]:
            passed.add((row["arm"], row["id"]))
    summary = {}
    for tier in ("near", "transfer", "all"):
        group = [g for g in GOALS if tier in {g["tier"], "all"}]
        verdicts = Counter(
            ("both" if base and adapter else "base_only" if base else "adapter_only" if adapter else "neither")
            for g in group
            for base, adapter in [((ARMS[0], g["id"]) in passed, (ARMS[1], g["id"]) in passed)]
        )
        summary[tier] = {"goals":len(group), **{k:verdicts[k] for k in ("both","base_only","adapter_only","neither")}}
    Path(destination).write_text(json.dumps({"summary":summary, "attempts":rows},ensure_ascii=False,indent=2)+"\n")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean", default="lean")
    sp = p.add_subparsers(dest="command", required=True)
    prep = sp.add_parser("prepare")
    prep.add_argument("output")
    run = sp.add_parser("score")
    run.add_argument("generation")
    run.add_argument("output")
    args = p.parse_args()
    if args.command == "prepare":
        prepare(args.lean, args.output)
    else:
        score(args.lean, args.generation, args.output)

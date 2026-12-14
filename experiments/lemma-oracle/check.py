"""Freeze a matched lemma-hint evaluation and score proof bodies with Lean."""
import argparse
from collections import Counter
from itertools import product
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from cases import CASES

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parents[1] / "eval"))
from verify import STD_AXIOMS, REJECT, TACTIC

ARMS = ("none", "related", "oracle")
MODELS = ("base", "adapter")
BASE_REV = "df3ce67c0e24480f20468b6ef2894622d69eb73b"
ADAPTER_REV = "48679d2f79cead6bb205d1ad1353060295865d38"


def dump(path, obj):
    Path(path).write_text(json.dumps(obj, ensure_ascii=False, indent=2) + "\n")


def lean_run(lean, text):
    with tempfile.TemporaryDirectory(prefix="zeta-oracle-") as temp:
        file = Path(temp) / "Probe.lean"
        file.write_text("import Lean\n" + text)
        try:
            p = subprocess.run([lean, "-j", "1", str(file)], cwd=temp, text=True,
                               capture_output=True, timeout=15)
            return p.returncode, p.stdout + p.stderr
        except subprocess.TimeoutExpired:
            return -1, "checker timeout"


def check(lean, case, body):
    _, _, binders, target, *_ = case
    return lean_run(lean,
        "set_option maxHeartbeats 150000\nset_option warningAsError true\n"
        "set_option linter.unusedSimpArgs false\n"
        f"theorem zetaOracle {binders} : {target} := by\n  "
        + body.replace("\n", "\n  ") + "\n#print axioms zetaOracle\n")


def accepted(code, out):
    if code:
        return False
    tail = out.splitlines()[-1] if out.strip() else ""
    if tail == "'zetaOracle' does not depend on any axioms":
        return True
    m = re.fullmatch(r"'zetaOracle' depends on axioms: \[([^\]]*)\]", tail)
    return bool(m and set(m[1].split(", ")) <= STD_AXIOMS)


def candidate(raw):
    s = raw.strip()
    fence = re.fullmatch(r"```(?:lean4?|Lean)?\n(.*?)\n```", s, re.DOTALL)
    if fence:
        s = fence[1].strip()
    # The continuation must be a tactic body, not a declaration or executable command.
    if (not 0 < len(s) <= 4096 or REJECT.search(s)
        or re.search(r"(?m)^\s*(?:axiom|theorem|lemma|def|import|namespace|section|end)\b", s)
        or any(ord(c) < 32 and c != "\n" for c in s)):
        return None
    return s if TACTIC.match(s) or re.match(r"(obtain|rcases|congr|specialize|by_cases|split)\b", s) else None


def freeze(lean, source_style=False):
    names = list(dict.fromkeys(x for c in CASES for x in c[4:6]))
    decl = {}
    for name in names:
        code, out = lean_run(lean, f"#check {name}\n")
        if code:
            raise RuntimeError((name, out))
        decl[name] = out.strip()
    prompts = []
    for case in CASES:
        id_, family, _, _, good, related, proof = case
        if not (good in proof and candidate(proof) == proof):
            raise ValueError((id_, "reference does not use declared lemma or fails format"))
        code, out = check(lean, case, "trace_state\n" + proof)
        if not accepted(code, out):
            raise RuntimeError((id_, out))
        state = out.rsplit("\n'zetaOracle'", 1)[0].strip()
        if "⊢" not in state:
            raise RuntimeError((id_, "missing goal state"))
        for arm, hint in zip(ARMS, ("None", decl[related], decl[good])):
            if source_style:
                binders, goal = case[2:4]
                comment = "\n".join("-- " + line for line in hint.splitlines())
                prompt = ("import Lean\n\n-- Candidate lemma:\n" + comment +
                          f"\n\ntheorem zetaProbe {binders} : {goal} := by\n  ")
            else:
                prompt = (f"Lean 4 goal state:\n{state}\n\nCandidate lemma:\n{hint}\n\n"
                          "Write only the Lean 4 tactic proof body to close the goal.\nNext tactic:\n")
            prompts.append({"id": id_, "family": family, "arm": arm, "prompt": prompt})
    dump(ROOT / ("source-prompts.json" if source_style else "prompts.json"), prompts)
    print(f"Verified {len(CASES)} references and rendered {len(prompts)} prompts")


def score(lean, generation, output):
    result = json.loads(Path(generation).read_text())
    rows = result["rows"]
    seeds = result["metadata"]["seeds"]
    if not seeds or len(set(seeds)) != len(seeds):
        raise ValueError("invalid seed list")
    by_id = {c[0]: c for c in CASES}
    expected = set(product(by_id, ARMS, MODELS, seeds))
    observed = {(r["id"], r["arm"], r["model"], r["seed"]) for r in rows}
    if len(rows) != len(expected) or observed != expected:
        raise ValueError("incomplete or unmatched generation")
    passed = set()
    for r in rows:
        c = by_id[r["id"]]
        body = candidate(r["completion"])
        status, log = check(lean, c, body) if body else (-2, "format rejected")
        r.update(accepted=accepted(status, log), checker_log=log,
                 names_oracle=bool(body and re.search(r"(?<![\w.])" + re.escape(c[4]) + r"(?![\w.])", body)))
        if r["accepted"]:
            passed.add((r["id"], r["arm"], r["model"]))
    table = {}
    for model in MODELS:
        stats = {}
        for arm in ARMS:
            ys = [i for i in by_id if (i, arm, model) in passed]
            stats[arm] = {"pass_at_k": len(ys), "solved": ys,
                          "families": dict(Counter(by_id[i][1] for i in ys))}
        oracle = set(stats["oracle"]["solved"])
        stats["oracle_only_vs_none"] = sorted(oracle - set(stats["none"]["solved"]))
        stats["none_only_vs_oracle"] = sorted(set(stats["none"]["solved"]) - oracle)
        stats["oracle_only_vs_related"] = sorted(oracle - set(stats["related"]["solved"]))
        table[model] = stats
    dump(output, {"metadata": result["metadata"], "goal_count": len(CASES), "models": table, "attempts": rows})
    print(json.dumps(table, indent=2))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean", default="lean")
    sub = p.add_subparsers(dest="command", required=True)
    f = sub.add_parser("freeze")
    f.add_argument("--source-style", action="store_true")
    s = sub.add_parser("score")
    s.add_argument("generation")
    s.add_argument("output")
    args = p.parse_args()
    if args.command == "freeze":
        freeze(args.lean, args.source_style)
    else:
        score(args.lean, args.generation, args.output)

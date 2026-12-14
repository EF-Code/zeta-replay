"""Stage one Lean-checked application, then evaluate generated proof work."""
import argparse
from collections import Counter
from itertools import product
import json
from pathlib import Path
import re
import sys
from concurrent.futures import ThreadPoolExecutor

from steps import STEPS

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent / "lemma-oracle"))
from check import CASES, accepted, candidate, check, dump

BY_ID = {c[0]: c for c in CASES}
ARMS = ("apply", "residual")
MODELS = ("base", "adapter")
MARKER = "ZETA_RESIDUAL"
# Fixed, benchmark-independent tactics. A failing alternative leaves the same goal.
SYMBOLIC = "first | assumption | rfl | omega | (simp_all <;> done) | (grind <;> done)"


def marked_trace(lean, case, prefix, suffix):
    # A reference suffix is required to close the entire theorem. The trace
    # comes from that same accepted proof; we never accept a placeholder proof.
    body = f"{prefix}\ntrace \"{MARKER}\"\ntrace_state\n{suffix}"
    code, log = check(lean, case, body)
    if not accepted(code, log):
        raise RuntimeError((case[0], log))
    start, state = log.split(MARKER + "\n", 1)
    state = state.rsplit("\n'zetaOracle'", 1)[0].strip()
    if state.count("⊢") != 1:
        raise ValueError((case[0], "expected one open residual", state))
    return state


def freeze(lean):
    oracle = json.loads((ROOT.parent / "lemma-oracle" / "prompts.json").read_text())
    original = {r["id"]: r["prompt"] for r in oracle if r["arm"] == "oracle"}
    states, prompts = [], []

    def one(c):
        i, family, _, _, name, *_ = c
        prefix, suffix = STEPS[i]
        if name not in prefix:
            raise ValueError((i, "trusted prefix did not name the supplied lemma"))
        state = marked_trace(lean, c, prefix, suffix)
        original_state, _, hint_block = original[i].partition("\n\nCandidate lemma:\n")
        hint = hint_block.split("\n\nWrite only", 1)[0]
        if state == original_state.removeprefix("Lean 4 goal state:\n").strip():
            raise ValueError((i, "trusted prefix did not change the state"))
        application = (original_state + f"\n\nCandidate lemma:\n{hint}\n\n"
                       "Write only the Lean 4 tactic that applies this lemma or adds its consequence to the context.\nNext tactic:\n")
        residual = (f"Lean 4 goal state:\n{state}\n\nCandidate lemma:\nNone\n\n"
                    "Write only the Lean 4 tactic proof body to close the goal.\nNext tactic:\n")
        row = {"id": i, "family": family, "prefix": prefix, "reference_suffix": suffix, "residual": state}
        return row, [{"id": i, "family": family, "arm": arm, "prompt": prompt}
                     for arm, prompt in zip(ARMS, (application, residual))]

    with ThreadPoolExecutor(max_workers=4) as executor:
        for row, pp in executor.map(one, CASES):
            states.append(row)
            prompts.extend(pp)
    dump(ROOT / "states.json", states)
    dump(ROOT / "prompts.json", prompts)
    print(f"Lean checked {len(states)} staged references, each with one open residual")


def symbolic(lean):
    def run(c):
        i = c[0]
        prefix = STEPS[i][0]
        rows = {}
        for arm, body in [("original", SYMBOLIC), ("staged", prefix + "\n" + SYMBOLIC)]:
            status, log = check(lean, c, body)
            rows[arm] = {"accepted": accepted(status, log), "checker_log": log}
        return {"id": i, **rows}
    with ThreadPoolExecutor(max_workers=4) as e:
        rows = list(e.map(run, CASES))
    dump(ROOT / "symbolic.json", {"tactic": SYMBOLIC, "rows": rows})
    print("symbolic", {arm: sum(r[arm]["accepted"] for r in rows) for arm in ("original","staged")})


def score(lean, generation, output):
    data = json.loads(Path(generation).read_text())
    rows = data["rows"]
    seeds = data["metadata"]["seeds"]
    expected = set(product(BY_ID, ARMS, MODELS, seeds))
    observed = {(r["id"], r["arm"], r["model"], r["seed"]) for r in rows}
    if len(rows) != len(expected) or observed != expected:
        raise ValueError("incomplete or unmatched generation")
    original = {r["id"]: r["prompt"].split("\n\nCandidate lemma:", 1)[0]
                .removeprefix("Lean 4 goal state:\n").strip()
                for r in json.loads((ROOT.parent / "lemma-oracle" / "prompts.json").read_text())
                if r["arm"] == "oracle"}
    def run(r):
        c = BY_ID[r["id"]]
        prefix, suffix = STEPS[r["id"]]
        body = candidate(r["completion"])
        named = False
        changed = False
        if body is None:
            verdict, log = "format_rejected", "format rejected"
        elif r["arm"] == "residual":
            status, log = check(lean, c, prefix + "\n" + body)
            verdict = "proof_accepted" if accepted(status, log) else "proof_rejected"
        else:
            # Independent full proofs are accepted as a stronger outcome.
            # For an open prefix, count only compatibility with the fixed,
            # independently verified suffix, not arbitrary state changes.
            name = c[4]
            named = bool(re.search(r"(?<![\w.])" + re.escape(name) + r"(?![\w.])", body))
            direct = accepted(*check(lean, c, body))
            if direct:
                verdict, log = "direct_proof", "accepted without suffix"
            else:
                if named:
                    # Auxiliary execution signal: allow only the expected
                    # open-goal error, not a parser/elaboration failure.
                    _, audit = check(lean, c, f'{body}\ntrace "{MARKER}"\ntrace_state')
                    errors = [line for line in audit.splitlines()
                              if re.search(r":\d+:\d+: error(?:\(|:)", line)]
                    if len(errors) == 1 and "unsolved goals" in errors[0] and MARKER+"\n" in audit:
                        tail = audit.split(MARKER+"\n", 1)[1].split("\n'zetaOracle'", 1)[0]
                        tail = re.split(r"(?m)^/[^\n]+:\d+:\d+:", tail, maxsplit=1)[0].strip()
                        changed = "⊢" in tail and tail != original[r["id"]]
                status, log = check(lean, c, body + "\n" + suffix)
                verdict = "compatible_application" if named and accepted(status, log) else (
                    "compatible_other_prefix" if accepted(status, log) else "application_rejected")
        return r | {"verdict": verdict, "named_reference_lemma": named,
                    "named_open_state_change": changed, "checker_log": log}
    with ThreadPoolExecutor(max_workers=4) as e:
        judged = list(e.map(run, rows))
    summary = {m: {a: dict(Counter(r["verdict"] for r in judged if r["arm"] == a and r["model"] == m))
                   for a in ARMS} for m in MODELS}
    dump(output, {"metadata": data["metadata"], "summary": summary, "attempts": judged})
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean", default="lean")
    sp = p.add_subparsers(dest="command", required=True)
    sp.add_parser("freeze")
    sp.add_parser("symbolic")
    s = sp.add_parser("score")
    s.add_argument("generation")
    s.add_argument("output")
    args = p.parse_args()
    if args.command == "freeze":
        freeze(args.lean)
    elif args.command == "symbolic":
        symbolic(args.lean)
    else:
        score(args.lean, args.generation, args.output)

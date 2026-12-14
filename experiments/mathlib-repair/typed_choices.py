"""Audit proof candidate availability, progress, and closure in Mathlib."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from mine import AXIOMS, FILES, REV, digest, instrument, run, select

NEW = {
    "Mathlib/Data/List/TakeDrop.lean": "transfer",
    "Mathlib/Data/Finset/Card.lean": "transfer",
    "Mathlib/Order/Interval/Set/Basic.lean": "transfer",
}
BUILTINS = ("apply Iff.intro", "apply And.intro", "apply Or.inl", "apply Or.inr",
            "apply Eq.symm", "apply le_antisymm", "apply Subset.antisymm",
            "exact rfl", "assumption", "constructor", "intro h")
WORDS = re.compile(r"[A-Za-z][A-Za-z0-9_'\.]*")
IDENT = r"[A-Za-z_][A-Za-z0-9_'.]*"
WIDTH = 4


def write(path, value):
    path.write_text(json.dumps(value, indent=2, ensure_ascii=False) + "\n")


def inspect(lean, source, cases, audit=False, details=False):
    rows = [r | {"id": str(i)} for i, (r, _) in enumerate(cases)]
    bodies = {str(i): tactic for i, (_, tactic) in enumerate(cases)}
    code, spans = instrument(source, rows, bodies, audit)
    with tempfile.TemporaryDirectory(prefix="zr-choice-") as d:
        path = Path(d) / "Probe.lean"
        path.write_text(code)
        p = subprocess.run([lean, "--json", str(path)], text=True, capture_output=True,
                           timeout=240, env=os.environ | {"LEAN_NUM_THREADS": "1"})
    if p.stderr.strip():
        raise RuntimeError(p.stderr)
    groups = [[] for _ in cases]
    for line in p.stdout.splitlines():
        m = json.loads(line)
        n = m["pos"]["line"]
        matching = [i for i, (lo, hi) in spans.items() if lo <= n <= hi]
        if matching:
            groups[matching[0]].append(m)
        elif m["severity"] == "error":
            raise RuntimeError(("outside probe", m))
    results = []
    for idx, ms in enumerate(groups):
        states = [m["data"] for m in ms if m["kind"] == "trace"]
        if len(states) != 1:
            raise RuntimeError((cases[idx][0]["id"], cases[idx][1], ms))
        errors = [m for m in ms if m["severity"] == "error"]
        residual = None
        if not errors:
            label = "closed"
            if audit:
                receipts = [m["data"] for m in ms if f".zrProbe{idx:03d}'" in m["data"]]
                if len(receipts) != 1:
                    raise RuntimeError(("missing audit", cases[idx], ms))
                axioms = re.search(r"depends on axioms: \[([^\]]*)\]", receipts[0])
                if axioms:
                    if not set(axioms[1].split(", ")) <= AXIOMS:
                        raise RuntimeError(receipts[0])
                elif "does not depend on any axioms" not in receipts[0]:
                    raise RuntimeError(receipts[0])
        elif len(errors) == 1 and errors[0]["kind"] == "Tactic.unsolvedGoals":
            residual = errors[0]["data"].removeprefix("unsolved goals\n")
            if not residual.strip() or residual.startswith("unsolved goals"):
                raise RuntimeError(errors[0])
            label = "unchanged" if residual.strip() == states[0].strip() else "progressed"
        else:
            label = "rejected"
        hints = []
        for m in ms:
            for l in m["data"].splitlines():
                match = re.fullmatch(r"\s*\[apply\] (exact .+)", l)
                if match and len(match[1]) <= 300 and not re.search(
                        r"\b(sorry|admit|native_decide|zrProbe\w*)\b|_private|--|/-|[;#]", match[1]):
                    hints.append(match[1])
        out = dict(state=states[0], label=label, residual=residual, hints=hints)
        if details:
            out["errors"] = [{"kind": m["kind"], "data": m["data"]} for m in errors]
            out["infos"] = [m["data"] for m in ms if m["severity"]=="information" and m["kind"]!="trace"]
        results.append(out)
    return results


def pool(r, source, state):
    """Rank nearby declarations by name overlap, not by the reference proof."""
    prefix = "\n".join(source.splitlines()[:r["anchor"]])
    words = {w.lower() for w in re.split(r"\W+|_", state) if len(w) > 2}
    declarations = re.findall(r"(?m)^\s*(?:theorem|lemma) (" + IDENT + r")[ (:{]", prefix)
    def score(n):
        return len(words & set(re.split(r"[_.]", n.lower())))
    nearby = [n for n in sorted(dict.fromkeys(reversed(declarations)), key=score, reverse=True) if score(n)][:8]
    names = []
    for l in state.splitlines():
        if l.startswith("⊢"):
            break
        if " : " in l:
            names.extend(n for n in l.split(" : ", 1)[0].split() if re.fullmatch(IDENT, n))
    return list(dict.fromkeys(["apply " + n for n in names[:8]]
                              + ["apply " + n for n in nearby] + list(BUILTINS)))


def process(lean, mathlib, name, with_exact, cap):
    raw = (mathlib / name).read_bytes()
    if raw != subprocess.check_output(["git", "-C", str(mathlib), "show", f"{REV}:{name}"]):
        raise ValueError("dirty input: " + name)
    source = raw.decode()
    rows = select(source, name, cap)
    if not rows:
        raise ValueError("empty file: " + name)
    ref = run(lean, source, rows, {r["id"]: r["chosen"] for r in rows}, "source")
    states = {key: val["state"] for key, val in ref.items()}
    cases = [(r, t) for r in rows for t in pool(r, source, states[r["id"]]) + ["skip"]]
    if with_exact:
        cases += [(r, "exact?") for r in rows]
    parallel = []
    for start in range(0, len(cases), 48):
        parallel.extend(inspect(lean, source, cases[start:start + 48], audit=True))
    by_id = {r["id"]: [] for r in rows}
    hints = []
    for (r, tactic), obs in zip(cases, parallel, strict=True):
        if obs.pop("state") != states[r["id"]]:
            raise RuntimeError(("state drift", r["id"], tactic))
        if tactic == "exact?":
            hints.extend((r, h) for h in obs["hints"][:1])
        else:
            del obs["hints"]
            by_id[r["id"]].append(dict(tactic=tactic, origin="control" if tactic == "skip" else "pool") | obs)
    if hints:
        checked = inspect(lean, source, hints, audit=True)
        for (r, tactic), obs in zip(hints, checked, strict=True):
            if obs.pop("state") != states[r["id"]]:
                raise RuntimeError(("hint state drift", r["id"]))
            del obs["hints"]
            by_id[r["id"]].append(dict(tactic=tactic, origin="exact_suggestion") | obs)
    records = []
    for r in rows:
        evaluated = by_id[r["id"]]
        control, = [x for x in evaluated if x["origin"] == "control"]
        if control["label"] != "unchanged":
            raise RuntimeError(("skip changed goal", r["id"], control))
        eligible = [x for x in evaluated if x["origin"] == "pool"
                    and x["label"] in {"closed", "progressed"}]
        # Selection may know a tactic type-checks and changes the state, not whether it closes.
        options = eligible[:WIDTH-1] + [control]
        exact = [x for x in evaluated if x["origin"] == "exact_suggestion" and x["label"] == "closed"]
        augmented = options
        if exact and exact[0]["tactic"] not in {x["tactic"] for x in options}:
            augmented = options[:WIDTH-2] + exact[:1] + [control]
        records.append(dict(id=r["id"], family=name, line=r["line"], state=states[r["id"]],
                            candidates=evaluated, shortlist=options, augmented=augmented))
    return name, digest(raw), records


def summarize(rows):
    return {
        "goals": len(rows),
        "by_family": dict(Counter(r["family"] for r in rows)),
        "pool_outcomes": dict(Counter(c["label"] for r in rows for c in r["candidates"] if c["origin"] == "pool")),
        "arms": {arm: {
            "any_application": sum(any(c["label"] in {"progressed", "closed"} for c in r[arm]) for r in rows),
            "any_close": sum(any(c["label"] == "closed" for c in r[arm]) for r in rows),
            "first_application_closes": sum(r[arm][0]["label"] == "closed" for r in rows),
            "uniform_expected_closes": sum(sum(c["label"] == "closed" for c in r[arm])/len(r[arm]) for r in rows),
            "shortlist_widths": dict(Counter(len(r[arm]) for r in rows)),
        } for arm in ("shortlist", "augmented")},
    }


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--mathlib", type=Path, required=True)
    p.add_argument("--lean", required=True)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--cohort", choices=("pilot", "transfer"), default="pilot")
    p.add_argument("--with-exact", action="store_true")
    p.add_argument("--cap", type=int, default=8)
    a = p.parse_args()
    if subprocess.check_output(["git", "-C", str(a.mathlib), "rev-parse", "HEAD"], text=True).strip() != REV:
        raise ValueError("unexpected Mathlib pin")
    files = FILES if a.cohort == "pilot" else NEW
    FILES.update(files)  # select() labels by source file.
    output = []
    hashes = {}
    with ThreadPoolExecutor(2) as ex:
        pending = [ex.submit(process, a.lean, a.mathlib, file, a.with_exact, a.cap) for file in files]
        for f in pending:
            file, sha, rows = f.result()
            output.extend(rows)
            hashes[file] = sha
            print(file, len(rows), flush=True)
    a.out.mkdir(parents=True, exist_ok=True)
    write(a.out / "choices.json", output)
    summary = summarize(output) | dict(mathlib_rev=REV, cohort=a.cohort, sources=hashes, with_exact=a.with_exact)
    write(a.out / "coverage.json", summary)
    print(json.dumps(summary, ensure_ascii=False), flush=True)


if __name__ == "__main__":
    main()

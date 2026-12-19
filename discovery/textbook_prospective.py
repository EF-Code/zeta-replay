"""Prospective paired replay; no training, oracle proofs or nominated hints."""
import argparse
import json
import re
import subprocess
from pathlib import Path
from . import textbook_transfer as tb
from .textbook_partial_probe import simple_candidates

SALT = "zr-prospective-2026-12-19-v1"
FAMILIES = ("Munkres",)
COUNT = 12
FIRST = "first | (intros; simp_all; done) | (intros; grind; done) | (intros; exact? +grind; done)"
LEAF = "first | (assumption; done) | (rfl; done) | (decide; done) | (solve_by_elim; done)"
CONTROL = "intros\n" + LEAF
SEARCH = "intros\napply?"
PIN = "leanprover/lean4:v4.34.0"
EXTRA_REFS = ('0650ebeda9f9cc5c8bb3a51026cf377a9e61a5a5', '105cbead4fc1a848066ed95523b2c61ad44a9427', '129aba702fb3ca57a71f7b29761d4c75e7543448', '3538774d94ed029de4df07ee4fb3fd6850bf00e5', '880059aa340496c319376ce52558c0d0f5b00d09', 'afcd602c8e3a05d38c2ac5d4a62a0d05eab32895', 'b4a9df8b305fbe6de128c831ec189592faf89d09', 'b7db1d359705a59373c960455e5c70b6299f31fd', 'e4fd57af350699f249765340cdccdd4b5fd35ee8')
MATHLIB = "5ed2965256430c3649e86755f9576b54eca72435"


def cohort(root):
    used = {r["case"] for r in tb.source(root)}
    # Conservatively exclude all case IDs mentioned anywhere in tracked prior experiments.
    for ref in ('afcd602c8e3a05d38c2ac5d4a62a0d05eab32895', *EXTRA_REFS):
        grep = subprocess.run(['git', 'grep', '-h', '-I', '-i', '-o', r'proofnet[-_][0-9][0-9]*',
                               ref, '--', 'experiments', 'discovery'], capture_output=True, text=True)
        if grep.returncode not in (0, 1):
            raise RuntimeError(grep.stderr)
        used.update("proofnet-" + n for n in re.findall(r"proofnet[-_](\d+)", grep.stdout, re.I))
    rows = []
    for f in (root / "proofnet-verified-latest").glob("proofnet-*.lean"):
        if f.stem in used:
            continue
        raw = f.read_bytes()
        clean = tb.COMMENTS.sub("", raw.decode())
        ds = list(tb.DECL.finditer(clean))
        tail = tb.BODY.search(clean)
        if len(ds) != 1 or not tail:
            continue
        d = ds[0]
        family = d[1].split("_")[0]
        head = clean[:d.start()].strip()
        stmt = clean[d.end():tail.start()].strip()
        if family not in FAMILIES or ":=" in stmt:
            continue
        if re.search(r"\b(sorry|admit|axiom|def|abbrev|macro|elab)\b", head + stmt):
            continue
        if any(line and not re.match(r"^(import |open |noncomputable section|variable |local notation )", line.lstrip()) for line in head.splitlines()):
            continue
        head = head.replace("import Mathlib\n", tb.IMPORTS + "\n") if head != "import Mathlib" else tb.IMPORTS
        rows.append(dict(case=f.stem, name=d[1], family=family, src_sha256=tb.digest(raw), prelude=head, statement=stmt))
    return [r for k in FAMILIES for r in sorted(
        (r for r in rows if r["family"] == k),
        key=lambda r: tb.digest(f"{SALT}:{r['case']}".encode()))[:COUNT]]


def trial(lean, root, row):
    def attempt(tactic):
        script = tb.render(row, tactic)
        result = tb.check(lean, root, script, True)
        if result["state"] == "proved":
            result["tactic"] = tactic
            result["certificate_sha256"] = tb.digest(script.encode())
        return result
    common = attempt(FIRST)
    if common["state"] == "proved":
        return dict(case=row["case"], common=common, control=None, replay=None)
    suggestion = attempt(SEARCH)
    names = simple_candidates(suggestion, 1)
    arms = {"control": CONTROL, "replay": CONTROL}
    if names:
        arms["replay"] = (
            f"intros\nfirst\n  | ({LEAF})\n  | (apply {names[0]} <;> (first | assumption | rfl | decide); done)")
    order = ("replay", "control") if int(row["src_sha256"][0], 16) % 2 else ("control", "replay")
    return dict(case=row["case"], common=common, discovery_state=suggestion["state"],
                candidates=names, order=order, **{k: attempt(arms[k]) for k in order})


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean")
    p.add_argument("--proofnet", required=True, type=Path)
    p.add_argument("--manifest", required=True, type=Path)
    p.add_argument("--out", type=Path)
    a = p.parse_args()
    root = a.proofnet.resolve()
    rows = cohort(root)
    if len(rows) != COUNT * len(FAMILIES):
        raise ValueError(f"incomplete prospective cohort: {len(rows)}")
    locked = dict(revision=tb.REV, salt=SALT, rows=[{k: r[k] for k in ("case", "name", "family", "src_sha256")} for r in rows])
    if a.out is None:
        if a.manifest.exists():
            raise FileExistsError(a.manifest)
        tb.dump(a.manifest, locked)
        return
    if json.loads(a.manifest.read_text()) != locked:
        raise ValueError("manifest or source changed")
    if (root / "lean-toolchain").read_text().strip() != PIN:
        raise ValueError("unexpected source toolchain pin")
    if "version 4.34.0" not in subprocess.check_output([a.lean, "--version"], text=True):
        raise ValueError("unexpected Lean compiler")
    if subprocess.check_output(["git", "-C", str(root / ".lake/packages/mathlib"), "rev-parse", "HEAD"], text=True).strip() != MATHLIB:
        raise ValueError("unexpected Mathlib commit")
    for statement, tactic, state in [(": True", "trivial", "proved"), (": False", "sorry", "audit_rejected")]:
        result = tb.check(a.lean, root, tb.render(dict(prelude="", statement=statement), tactic), True)
        if result["state"] != state:
            raise RuntimeError(f"kernel canary failed: {result}")
    trials = []
    for row in rows:
        outcome = trial(a.lean, root, row)
        trials.append(outcome)
        tb.dump(a.out, dict(manifest_sha256=tb.digest(a.manifest.read_bytes()), trials=trials))
        print(row["case"], {k: (outcome[k] or {}).get("state") for k in ("common", "control", "replay")}, flush=True)


if __name__ == "__main__":
    main()


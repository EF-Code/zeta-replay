"""Bounded second-state retrieval, compared to wider root suggestions."""
import re
import subprocess
import time
from . import textbook_transfer as tb

PROPOSAL = re.compile(r"(?m)^\s*\[apply\] (?:refine|exact) ((?:[A-Za-z_][\w']*\.)*[A-Za-z_][\w']*)(?=\s|$)")
SHARED = """first
  | (intros; simp_all; done)
  | (intros; grind; done)
  | (intros; exact? +grind; done)
  | (intros; solve_by_elim; done)"""
LEAF = "(first | assumption | rfl | solve_by_elim | decide)"
EXPLORE = "intros\napply?"
ARMS = ("width", "depth")


def proposals(result, limit=4):
    return list(dict.fromkeys(m[1] for level, msg in result.get("messages", ())
                              if level == "information" for m in PROPOSAL.finditer(msg)))[:limit]


def branch(name, child=None):
    if not name or not all(re.fullmatch(r"[A-Za-z_][\w']*", k) for k in name.split(".")):
        raise ValueError("invalid root name")
    if child and not all(re.fullmatch(r"[A-Za-z_][\w']*", k) for k in child.split(".")):
        raise ValueError("invalid child name")
    if not child:
        return f"(apply {name} <;> {LEAF}; done)"
    return f"(apply {name} <;> (first | ({LEAF}; done) | (apply {child} <;> {LEAF}; done)); done)"


def final_tactic(names, child=None, width=False):
    entries = [branch(n) for n in (names if width else names[:1])]
    if child and names:
        entries.append(branch(names[0], child))
    return "intros\nfirst\n  | (" + LEAF + "; done)" + "".join("\n  | " + e for e in entries)


def run_case(lean, root, row):
    def attempt(tactic, audited=True):
        started = time.monotonic()
        src = tb.render(row, tactic)
        if not audited:
            # Force diagnostics to survive even if apply? produces a closed
            # exploratory term. This run is never a proof certificate.
            src += '\n#check zr_nonexistent_exploratory_sentinel\n'
        r = tb.check(lean, root, src, True)
        r["elapsed_seconds"] = round(time.monotonic() - started, 3)
        if audited and r["state"] == "proved":
            r["certificate_sha256"] = tb.digest(src.encode())
            r["tactic"] = tactic
        return r
    shared = attempt(SHARED)
    if shared["state"] == "proved":
        return dict(common=shared, arms={})
    found = attempt(EXPLORE, False)
    names = proposals(found)
    if not names:
        return dict(common=shared, root_stage=found["state"], root_names=[], arms={})
    def arm(which):
        scout = None
        child = None
        if which == "depth":
            scout = attempt(f"intros\napply {names[0]}\nfocus (apply?)", False)
            child = next(iter([n for n in proposals(scout) if n != names[0]]), None)
            out = attempt(final_tactic(names, child))
        else:
            scout = attempt("intros\ntry (simp only at *)\napply?", False)
            wider = list(dict.fromkeys(names + proposals(scout)))[:6]
            out = attempt(final_tactic(wider, width=True))
        return dict(exploratory_state=scout and scout["state"], child=child, final=out)
    order = ARMS if int(row["src_sha256"][0], 16) % 2 == 0 else ARMS[::-1]
    return dict(common=shared, root_stage=found["state"], root_names=names, order=order,
                arms={which: arm(which) for which in order})

PRIOR = "9a4a5d5c5c31b6461b4a80ad9fe9a80c244ae17b"
SALT = "zr-open-subgoal-proofnet-01"
FAMILIES = {"Munkres": 5, "Rudin": 9}


def cohort(root):
    from . import textbook_prospective as prior
    prior.EXTRA_REFS = (*prior.EXTRA_REFS, PRIOR)
    prior.SALT = SALT
    prior.FAMILIES = tuple(FAMILIES)
    prior.COUNT = 1000
    # No arithmetic or number-theory families. Review statements before lock.
    return [r for f,n in FAMILIES.items() for r in
            [r for r in prior.cohort(root) if r["family"] == f and r["case"] != "proofnet-149"][:n]]


def main():
    import argparse
    import json
    from pathlib import Path
    from . import textbook_prospective as old
    from concurrent.futures import ThreadPoolExecutor
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--proofnet", type=Path, required=True)
    p.add_argument("--manifest", type=Path, required=True)
    p.add_argument("--lean")
    p.add_argument("--out", type=Path)
    a = p.parse_args()
    root = a.proofnet.resolve()
    rows = cohort(root)
    if len(rows) != sum(FAMILIES.values()):
        raise RuntimeError(f"incomplete fixed cohort: {len(rows)}")
    manifest = dict(salt=SALT, source=tb.REV, rows=[{k: r[k] for k in
                    ("case", "name", "family", "src_sha256")} for r in rows])
    if not a.out:
        if a.manifest.exists():
            raise FileExistsError(a.manifest)
        tb.dump(a.manifest, manifest)
        return
    if json.loads(a.manifest.read_text()) != manifest:
        raise ValueError("manifest mismatch")
    for command, needle in [([a.lean, "--version"], "version 4.34.0"),
                             (["git", "-C", str(root/".lake/packages/mathlib"), "rev-parse", "HEAD"], old.MATHLIB)]:
        if needle not in subprocess.check_output(command, text=True):
            raise ValueError("toolchain mismatch")
    for stmt, body, expected in ((": True", "trivial", "proved"), (": False", "sorry", "audit_rejected")):
        c = tb.check(a.lean, root, tb.render(dict(prelude="", statement=stmt), body), True)
        if c["state"] != expected:
            raise RuntimeError(f"kernel canary: {c}")
    def trial(row):
        ell = tb.check(a.lean, root, tb.render(row, None), False)
        if ell["state"] != "elaborated":
            return dict(case=row["case"], elaboration=ell, arms={})
        result = run_case(a.lean, root, row)
        checks = [result["common"], *(r["final"] for r in result["arms"].values())]
        for r in checks:
            if r["state"] != "proved":
                continue
            src = tb.render(row, r["tactic"])
            second = tb.check(a.lean, root, src, True)
            if second["state"] != "proved" or second["axioms"] != r["axioms"]:
                raise RuntimeError("certificate independent replay disagreed")
            r["independent_replay"] = second["state"]
        return dict(case=row["case"], elaboration=ell["state"], **result)
    receipt = dict(manifest_sha256=tb.digest(a.manifest.read_bytes()),
                   runner_sha256=tb.digest(Path(__file__).read_bytes()), rows=[])
    if a.out.exists():
        saved = json.loads(a.out.read_text())
        if any(saved[k] != receipt[k] for k in ("manifest_sha256", "runner_sha256")):
            raise ValueError("cannot resume with a different manifest or runner")
        if [r["case"] for r in saved["rows"]] != [r["case"] for r in rows[:len(saved["rows"])]]:
            raise ValueError("checkpoint is not an exact prefix of the registered cohort")
        receipt = saved
    with ThreadPoolExecutor(max_workers=2) as pool:
        for result in pool.map(trial, rows[len(receipt["rows"]):]):
            receipt["rows"].append(result)
            tb.dump(a.out, receipt)
            print(result["case"], [r["final"]["state"] for r in result["arms"].values()], flush=True)


if __name__ == "__main__":
    main()


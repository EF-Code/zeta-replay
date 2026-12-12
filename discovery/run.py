"""Bounded enumerative conjecture search with independent Lean acceptance."""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import re
import shutil
import subprocess
import tempfile
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parent
CONTEXT = (ROOT / "Context.lean").read_text(encoding="utf-8")
AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
BOUND = 6
CHALLENGE_BOUND = 8
VERSION = "4.36.0"


@dataclass(frozen=True)
class Stats:
    rights: int
    downs: int
    area: int

    @classmethod
    def measure(cls, word: str) -> Stats:
        # Count pairs directly; Lean uses a structurally recursive definition.
        return cls(word.count("R"), word.count("D"),
                   sum(a == "R" and b == "D" for a, b in itertools.combinations(word, 2)))


FLIP = str.maketrans("DR", "RD")
TERMS = {
    "flip_rights": ("rights (swapSteps xs)", lambda a, b: b.rights),
    "flip_downs": ("downs (swapSteps xs)", lambda a, b: b.downs),
    "flip_area": ("area (swapSteps xs)", lambda a, b: b.area),
    "area_pair": ("area (swapSteps xs) + area xs", lambda a, b: b.area + a.area),
    "rights": ("rights xs", lambda a, b: a.rights),
    "downs": ("downs xs", lambda a, b: a.downs),
    "area": ("area xs", lambda a, b: a.area),
    "capacity": ("rights xs * downs xs", lambda a, b: a.rights * a.downs),
    "nine": ("9", lambda a, b: 9),
}


@dataclass(frozen=True)
class Candidate:
    lhs: str
    op: str
    rhs: str

    @property
    def name(self) -> str:
        return f"law_{self.lhs}_{'eq' if self.op == '=' else 'le'}_{self.rhs}"

    @property
    def statement(self) -> str:
        return f"{TERMS[self.lhs][0]} {self.op} {TERMS[self.rhs][0]}"

    def evaluate(self, word: str) -> tuple[bool, int, int]:
        args = Stats.measure(word), Stats.measure(word.translate(FLIP))
        x, y = TERMS[self.lhs][1](*args), TERMS[self.rhs][1](*args)
        return (x == y if self.op == "=" else x <= y), x, y


def enumerate_candidates() -> list[Candidate]:
    left = ("flip_rights", "flip_downs", "flip_area", "area_pair")
    right = ("rights", "downs", "area", "capacity")
    return [Candidate(a, "=", b) for a, b in itertools.product(left, right)] + [
        Candidate("area_pair", "≤", "nine"),
    ]


def words(lo: int, hi: int):
    for n in range(lo, hi + 1):
        for word in itertools.product("DR", repeat=n):
            yield "".join(word)


def screen(c: Candidate, cases: list[str]) -> tuple[dict | None, int]:
    for i, w in enumerate(cases, start=1):
        ok, left, right = c.evaluate(w)
        if not ok:
            return {"word": w, "lhs": left, "rhs": right}, i
    return None, len(cases)


def source(body: str) -> str:
    return CONTEXT + "\nopen ZetaDiscovery ZetaDiscovery.Step\nset_option linter.unusedSimpArgs false\n" + body


def check(lean: str, established: str, candidate: str, names: list[str], *, render=source) -> bool:
    audits = "".join(f"#print axioms {name}\n" for name in names)
    with tempfile.TemporaryDirectory(prefix="zeta-check-") as tmp:
        f = Path(tmp, "Proof.lean")
        f.write_text(render(established + candidate + audits), encoding="utf-8")
        try:
            p = subprocess.run([lean, str(f)], cwd=tmp, text=True,
                               capture_output=True, timeout=30)
        except subprocess.TimeoutExpired:
            return False
    if p.returncode or p.stderr.strip() or re.search(r"\b(?:warning|error):", p.stdout):
        return False
    for name in names:
        if f"'{name}' does not depend on any axioms" in p.stdout:
            continue
        dep = re.search(rf"'{re.escape(name)}' depends on axioms: \[([^\]]*)\]", p.stdout)
        if not dep or not set(dep[1].split(", ")).issubset(AXIOMS):
            return False
    return True


def theorem(c: Candidate, earlier: list[str], induct: bool) -> str:
    prefix = f"theorem {c.name} (xs : List Step) : {c.statement} := by\n"
    if not induct:
        return prefix + "  rfl\n\n"
    simp = ", ".join(["swapSteps", "rights", "downs", "area", "Nat.succ_mul", "Nat.mul_succ", *earlier])
    return (prefix + "  induction xs with\n"
            "  | nil => decide\n"
            f"  | cons s xs ih => cases s <;> simp only [{simp}] at ih ⊢ <;> omega\n\n")


def run(lean: str, priority: list[str]) -> tuple[dict, str]:
    ordinary = list(words(0, BOUND))
    if not all(w in ordinary for w in priority):
        raise ValueError("prior witnesses must be words from the screen domain")
    screen_cases = list(dict.fromkeys(priority + ordinary))
    challenge = list(words(BOUND + 1, CHALLENGE_BOUND))
    rows, proved_names, witness_pool = [], [], []
    proved = ""
    for c in enumerate_candidates():
        w, checks = screen(c, screen_cases)
        record = dict(id=c.name, statement=c.statement, screen_checks=checks, proof_attempts=0)
        if w is not None:
            record.update(status="screen_refuted", witness=w)
            witness_pool.append(w["word"])
        else:
            for strategy in (False, True):
                attempt = theorem(c, proved_names, strategy)
                record["proof_attempts"] += 1
                if check(lean, proved, attempt, [c.name]):
                    proved += attempt
                    proved_names.append(c.name)
                    record.update(status="lean_verified", strategy="induction" if strategy else "rfl")
                    break
            else:
                w, n = screen(c, challenge)
                record.update(status="challenge_refuted" if w is not None else "unresolved",
                              challenge_checks=n, witness=w)
        rows.append(record)
    if not proved_names or not check(lean, "", proved, proved_names):
        raise RuntimeError("certificate batch failed independent recheck")
    audits = "".join(f"#print axioms {name}\n" for name in proved_names)
    report = {
        "screen_max_length": BOUND, "challenge_max_length": CHALLENGE_BOUND,
        "screen_checks": sum(r["screen_checks"] for r in rows),
        "proof_attempts": sum(r["proof_attempts"] for r in rows),
        "verified": proved_names, "screen_witnesses": list(dict.fromkeys(witness_pool)),
        "candidates": rows,
    }
    return report, source(proved + audits)


def certify_witnesses(lean: str, report: dict) -> str:
    body, names = "", []
    for row in report["candidates"]:
        witness = row.get("witness")
        if witness is None:
            continue
        word = witness["word"]
        steps = ", ".join({"D": "down", "R": "right"}[letter] for letter in word)
        name = "refute_" + row["id"]
        names.append(name)
        predicate = re.sub(r"\bxs\b", f"([{steps}] : List Step)", row["statement"])
        body += f"theorem {name} : ¬ ({predicate}) := by decide\n"
    if not names or not check(lean, "", body, names):
        raise RuntimeError("Lean disagreed with an enumerated witness")
    return source(body + "".join(f"#print axioms {name}\n" for name in names))


def main() -> None:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean", default="lean")
    p.add_argument("--out", type=Path, required=True)
    args = p.parse_args()
    lean = shutil.which(args.lean)
    if not lean:
        p.error("Lean executable not found")
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if not re.search(rf"\bversion {re.escape(VERSION)},", version):
        p.error(f"expected Lean {VERSION}: {version}")
    cold, certs = run(lean, [])
    replay, replay_certs = run(lean, cold["screen_witnesses"])
    if certs != replay_certs or cold["verified"] != replay["verified"]:
        raise RuntimeError("counterexample replay changed the verified artifact")
    witness_file = certify_witnesses(lean, cold)
    certify_witnesses(lean, replay)
    args.out.mkdir(parents=True, exist_ok=False)
    (args.out / "Verified.lean").write_text(certs, encoding="utf-8")
    (args.out / "Refutations.lean").write_text(witness_file, encoding="utf-8")
    report = {"lean": version, "refutations_sha256": hashlib.sha256(witness_file.encode()).hexdigest(), "certificate_sha256": hashlib.sha256(certs.encode()).hexdigest(),
              "cold": cold, "replay": replay}
    (args.out / "run.json").write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n")
    print(f"verified={len(cold['verified'])}, cold_checks={cold['screen_checks']}, "
          f"replay_checks={replay['screen_checks']}, proof_attempts={cold['proof_attempts']}")


if __name__ == "__main__":
    main()

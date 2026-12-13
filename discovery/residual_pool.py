"""Build a deterministic, source-pinned pool without running any prover."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re

from discovery import staged_gate, upstream_gate

PLAN = Path(__file__).with_name("scale_residual") / "sampling.json"
START = re.compile(r"^(?:example\b|(?:private )?theorem [^\s:(]+)")
DELIM = re.compile(r"\s*:= by\b")
REVISION = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
SEED = "zetareplay-residual-v1"
EXTRAS = {
    "norm_cast": (26,), "grind_list3": (9,), "grind_list_count": (3,), "grind_list_find": (2,),
    "grind_list_perm": (2,), "grind_list_sublist": (2,4),
}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def parse(lines, start, end):
    raw = "\n".join(lines[start-1:end])
    header, body = DELIM.split(raw, maxsplit=1)
    statement = START.sub("", header, count=1).strip()
    reference = body[1:] if body.startswith("\n") else "  " + body.lstrip()
    return statement, reference


def key(statement):
    return re.sub(r"\s+", "", re.sub(r"--[^\n]*", "", statement))


def spans(lines):
    for i, line in enumerate(lines):
        if not START.match(line):
            continue
        end = i + 1
        while end < len(lines) and (not lines[end].strip() or lines[end][0].isspace()):
            end += 1
        while end > i and not lines[end-1].strip():
            end -= 1
        block = "\n".join(lines[i:end])
        if DELIM.search(block) and len(block) <= 4000 and not re.search(r"\b(?:sorry|admit)\b", block):
            yield i+1, end


def make(root, plan):
    taken = set()
    earlier = set()
    for m in (upstream_gate.MANIFEST, staged_gate.MANIFEST):
        for src in json.loads(m.read_text())["sources"]:
            earlier.update((src["path"], q["lines"][0]) for q in src["goals"])
            path = root / src["path"]
            if path.is_file():
                lines = path.read_text().splitlines()
                taken.update(key(parse(lines, *q["lines"])[0]) for q in src["goals"])
    sources = []
    for family, files in plan.items():
        for stem, limit in files.items():
            rel = f"tests/elab/{stem}.lean"
            data = (root / rel).read_bytes()
            lines = data.decode().splitlines()
            context = "\n".join(lines[n-1] for n in EXTRAS.get(stem, ())) + "\n"
            candidates = []
            for start,end in spans(lines):
                stat, _ = parse(lines,start,end)
                if (rel,start) in earlier or key(stat) in taken:
                    continue
                token = digest(f"{SEED}:{rel}:{start}".encode())
                candidates.append((token,start,end,stat))
            chosen = []
            for _, start, end, stat in sorted(candidates):
                normalized = key(stat)
                if normalized in taken:
                    continue
                taken.add(normalized)
                chosen.append({"id":f"{stem}_{start}","lines":[start,end],"statement_sha256":digest(stat.encode())})
                if len(chosen) == limit:
                    break
            if chosen:
                sources.append({"path":rel,"family":family,"sha256":digest(data),
                                "context":context,"goals":chosen})
    return {"repository":"https://github.com/leanprover/lean4","revision":REVISION,"seed":SEED,
            "sources":sources,"planned_count":sum(len(s["goals"]) for s in sources)}


def load(root, pool):
    for src in pool["sources"]:
        data = (root / src["path"]).read_bytes()
        if digest(data) != src["sha256"]:
            raise ValueError(f"source digest mismatch: {src['path']}")
        lines = data.decode().splitlines()
        for item in src["goals"]:
            statement, ref = parse(lines, *item["lines"])
            if digest(statement.encode()) != item["statement_sha256"]:
                raise ValueError(f"statement digest mismatch: {item['id']}")
            yield {**item, "path":src["path"], "family":src["family"],
                   "context":src["context"], "statement":statement, "reference":ref}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--sources", required=True, type=Path)
    p.add_argument("--out", required=True, type=Path)
    p.add_argument("--plan", type=Path, default=PLAN)
    a = p.parse_args()
    pool = make(a.sources, json.loads(a.plan.read_text()))
    a.out.write_text(json.dumps(pool, indent=2, ensure_ascii=False) + "\n")
    print(pool["planned_count"], "frozen candidates")

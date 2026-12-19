"""Select named source instances by a frozen syntax rule, without proving them."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import subprocess

PIN = "5ed2965256430c3649e86755f9576b54eca72435"
SALT = "zr-named-transport-wide-v1"
DIRECTORIES = ("Combinatorics", "MeasureTheory", "CategoryTheory", "Topology", "Data/Set", "Order/Filter")
EXCLUDED = {
    "Mathlib/Order/Filter/AtTopBot/CountablyGenerated.lean",
    "Mathlib/Data/Set/Finite/Monad.lean", "Mathlib/Data/Set/Finite/Basic.lean",
    "Mathlib/Topology/Compactification/OnePoint/Basic.lean",
    "Mathlib/Topology/OpenPartialHomeomorph/Basic.lean", "Mathlib/Topology/MetricSpace/Infsep.lean",
    "Mathlib/Topology/UniformSpace/Basic.lean", "Mathlib/Topology/UniformSpace/Pi.lean",
    "Mathlib/Order/Filter/CountablyGenerated.lean", "Mathlib/Topology/Clopen.lean",
    "Mathlib/Combinatorics/SimpleGraph/Basic.lean",
    "Mathlib/MeasureTheory/Measure/Typeclasses/Finite.lean",
    "Mathlib/CategoryTheory/Subobject/Lattice.lean",
}
UNRELATED_OR_REUSED = re.compile(r"Galois|ZMod|FiniteField|Cyclotomic|UniformSpace|Crypt|Modular", re.I)
QUOTA_PER_DIRECTORY = 5
QUOTA_PER_HEAD = 3
LIMIT = 18
PATTERN = re.compile(
    r"(?m)^(?:noncomputable )?instance(?: \(priority := [0-9]+\))? "
    r"(?P<name>[A-Za-z_][\w.']*)\s*"
    r"(?P<header>(?:(?!\n[^\s])[\s\S]){1,550}?)\s*:= by\n"
    r"  (?:rw|simp only) \[[^\n,]+\]\n  infer_instance\s*(?=\n[^ ]|\Z)")
SCOPE = re.compile(r"(?m)^(?:(namespace) ([\w.']+)|((?:noncomputable |public )?section)\b|(end)\b)")


def top_level_type(s):
    depth = 0
    for i, ch in enumerate(s):
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩":
            depth -= 1
        elif ch == ":" and depth == 0:
            return s[i+1:].strip()
    return ""


def qualify(text, pos, name):
    stack = []
    for m in SCOPE.finditer(text, 0, pos):
        if m[1]:
            stack.append(m[2])
        elif m[3]:
            stack.append("")
        elif stack:
            stack.pop()
    return ".".join([*(n for n in stack if n), name])


def inventory(root):
    if subprocess.check_output(["git","-C",str(root),"rev-parse","HEAD"],text=True).strip()!=PIN:
        raise ValueError("Mathlib source revision drift")
    pool=[]
    for family in DIRECTORIES:
        for path in sorted((root/"Mathlib"/family).rglob("*.lean")):
            rel=path.relative_to(root).as_posix()
            if rel in EXCLUDED or UNRELATED_OR_REUSED.search(rel):
                continue
            raw=path.read_bytes()
            s=raw.decode()
            for m in PATTERN.finditer(s):
                result=top_level_type(m["header"])
                if not result or UNRELATED_OR_REUSED.search(m["header"]):
                    continue
                head=re.match(r"[\w.']+",result)
                if head:
                    cl=head[0].split(".")[-1]
                else:
                    match=re.search(r"\)\.([\w']+)",result)
                    cl=match[1] if match else "unknown"
                name=qualify(s,m.start(),m["name"])
                pool.append(dict(id=name, module=rel[:-5].replace("/", "."), source=rel,
                                 source_sha256=hashlib.sha256(raw).hexdigest(), family=family,
                                 class_head=cl, line=s.count("\n",0,m.start())+1))
    pool.sort(key=lambda row:hashlib.sha256((SALT+":"+row["id"]).encode()).hexdigest())
    families, classes=Counter(),Counter()
    seen=set()
    picked=[]
    for row in pool:
        fam,cl,source=row["family"],row["class_head"],row["source"]
        if families[fam]>=QUOTA_PER_DIRECTORY or classes[cl]>=QUOTA_PER_HEAD or source in seen:
            continue
        families[fam]+=1
        classes[cl]+=1
        seen.add(source)
        picked.append(row)
        if len(picked)==LIMIT:
            break
    return dict(mathlib_revision=PIN, salt=SALT, directories=DIRECTORIES,
                exclusions=sorted(EXCLUDED), excluded_tag_regex=UNRELATED_OR_REUSED.pattern,
                quota_per_directory=QUOTA_PER_DIRECTORY,quota_per_class_head=QUOTA_PER_HEAD,
                quota_per_source_module=1,max_cases=LIMIT,eligible_count=len(pool),
                eligible_by_directory=dict(Counter(r["family"] for r in pool)),
                selected=picked,
                controls_note="Earlier independent false graph and nonclass graph controls remain separate guard canaries and are not fresh targets.")


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--mathlib",required=True,type=Path)
    a=p.parse_args()
    print(json.dumps(inventory(a.mathlib.resolve()),indent=2))


if __name__=="__main__":
    main()


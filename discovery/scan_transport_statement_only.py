"""Freeze a class-head-only public inventory, independent of source proof tactics."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import subprocess

from . import scan_transport_sources as old

PIN = old.PIN
SALT = "zr-statement-only-class-residual-v1"
AREAS = (
    "CategoryTheory/Subobject", "Topology/Compactness", "Combinatorics/SimpleGraph",
    "MeasureTheory/Measure", "Data/Set/Finite", "Order/Filter",
)
HEADS = {"IsIso", "Finite", "Fintype", "IsFiniteMeasure", "IsProbabilityMeasure",
         "IsCountablyGenerated", "NeBot", "Subsingleton", "Countable",
         "CompactSpace", "LocallyCompactSpace", "IsClosedUnderIsomorphisms"}
START = re.compile(r"(?m)^(?:noncomputable )?instance(?: \(priority := [0-9]+\))? ([A-Za-z_][\w.']*)\s*")
FORBIDDEN = old.UNRELATED_OR_REUSED
LIMIT = 12
PER_AREA = 3
PER_CLASS = 3


def declaration_header(text, start):
    stack = []
    for i in range(start,min(len(text),start+1000)):
        c=text[i]
        if c in "([{⟨":
            stack.append(c)
        elif c in ")]}⟩":
            if stack:
                stack.pop()
        if not stack:
            if text.startswith(":=",i) or (text.startswith("where",i) and
                                            i>start and text[i-1].isspace() and
                                            text[i+5:i+6].isspace()):
                return text[start:i]
            if c=="\n" and i+1<len(text) and not text[i+1].isspace():
                return ""
    return ""


def list_modules(root):
    local=root/".lake/build/lib/lean"
    return [p.relative_to(local).as_posix()[:-6].replace("/",".") for area in AREAS
            for p in sorted((local/"Mathlib"/area).rglob("*.olean"))]


def inventory(root, available, earlier):
    if subprocess.check_output(["git","-C",str(root),"rev-parse","HEAD"],text=True).strip()!=PIN:
        raise ValueError("Mathlib revision mismatch")
    excluded=set(old.EXCLUDED)
    for rel in earlier:
        excluded.add(rel)
    accepted=[]
    available=set(available)
    for family in AREAS:
        for p in sorted((root/"Mathlib"/family).rglob("*.lean")):
            rel=p.relative_to(root).as_posix()
            module=rel[:-5].replace("/",".")
            if module not in available or rel in excluded or FORBIDDEN.search(rel):
                continue
            raw=p.read_bytes()
            text=raw.decode()
            for m in START.finditer(text):
                header=declaration_header(text,m.end())
                target=old.top_level_type(header)
                if not target or FORBIDDEN.search(header):
                    continue
                first=re.match(r"[\w.']+",target)
                if first:
                    cls=first[0].split(".")[-1]
                else:
                    last=re.search(r"\)\.([\w']+)",target)
                    cls=last[1] if last else ""
                if cls not in HEADS:
                    continue
                full=old.qualify(text,m.start(),m[1])
                accepted.append(dict(id=full,module=module,source=rel,family=family,class_head=cls,
                                     source_sha256=hashlib.sha256(raw).hexdigest(),
                                     header_sha256=hashlib.sha256(header.encode()).hexdigest()))
    accepted.sort(key=lambda r:hashlib.sha256((SALT+":"+r["id"]).encode()).hexdigest())
    selected=[]
    areas,heads=Counter(),Counter()
    modules=set()
    for r in accepted:
        area,head,module=r["family"],r["class_head"],r["module"]
        if areas[area]>=PER_AREA or heads[head]>=PER_CLASS or module in modules:
            continue
        areas[area]+=1
        heads[head]+=1
        modules.add(module)
        selected.append(r)
        if len(selected)==LIMIT:
            break
    return dict(mathlib_revision=PIN,salt=SALT,areas=AREAS,allowed_heads=sorted(HEADS),
                available_modules=sorted(available),excluded_modules=sorted(excluded),max_cases=LIMIT,
                max_per_area=PER_AREA,max_per_head=PER_CLASS,max_per_module=1,
                eligible=len(accepted),counts_by_area=dict(Counter(r["family"] for r in accepted)),
                selected=selected,comparison="same native simp_all/grind/bare infer_instance and bounded Aesop; add one optional automatic transport route; both one process at 250000 heartbeats / 50 seconds; exact source instances masked")


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--mathlib",type=Path,required=True)
    p.add_argument("--prior-wide",type=Path,required=True)
    a=p.parse_args()
    root=a.mathlib.resolve()
    old_rows=json.loads(a.prior_wide.read_text())["selected"]
    print(json.dumps(inventory(root,list_modules(root),[r["source"] for r in old_rows]),indent=2))


if __name__=="__main__":
    main()


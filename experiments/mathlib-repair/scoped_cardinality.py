"""Test a bounded, goal-routed Finset lemma list on unseen source modules."""
import argparse
from pathlib import Path
import re
import subprocess

from mine import FILES, REV, digest, run, select
from structural_choices import RESIDUAL
from typed_choices import inspect, write

FILES_TO_TEST = tuple("Mathlib/Data/Finset/"+f+".lean" for f in ("Prod","Filter","Sups","Union","Option"))
ROUTES = (
    (r"\b(?:product|sigma)\b|×ˢ", ["rw [Finset.card_product]", "apply Finset.card_le_card"]),
    (r"\bfilter\b", ["apply Finset.card_filter_le", "rw [Finset.card_filter_eq_iff]"]),
    (r"\bimage\b", ["apply Finset.card_image_le", "rw [Finset.card_image_iff]"]),
    (r"∪|∩", ["rw [Finset.card_union]", "rw [Finset.card_inter]"]),
    (r"\bNonempty\b|0 <", ["rw [Finset.card_pos]", "rw [Finset.card_eq_zero]"]),
    (r"\b(?:erase|insert)\b", ["rw [Finset.card_erase_eq_ite]", "rw [Finset.card_insert_eq_ite]"]),
    (r"#|\bcard\b", ["apply Finset.card_le_card", "rw [Finset.card_eq_zero]"]),
)


def pool(state):
    target=state.rsplit("⊢",1)[-1]
    return list(dict.fromkeys(t for pat,tactics in ROUTES if re.search(pat,target) for t in tactics))[:4]


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--mathlib",type=Path,required=True)
    p.add_argument("--lean",required=True)
    p.add_argument("--out",type=Path,required=True)
    a=p.parse_args()
    if subprocess.check_output(["git","-C",str(a.mathlib),"rev-parse","HEAD"],text=True).strip()!=REV:
        raise ValueError("unexpected Mathlib pin")
    all_rows=[]
    sources={}
    for f in FILES_TO_TEST:
        raw=(a.mathlib/f).read_bytes()
        if raw!=subprocess.check_output(["git","-C",str(a.mathlib),"show",f"{REV}:{f}"]):
            raise ValueError("dirty source: "+f)
        source=raw.decode()
        FILES[f]="cardinality_transfer"
        rows=[r for r in select(source,f,500)
              if "#" in r["binder_target"] or re.search(r"\b(?:card|Nonempty)\b",r["binder_target"])][:4]
        if not rows:
            raise ValueError("empty pinned family: "+f)
        sources[f]=digest(raw)
        ref=run(a.lean,source,rows,{r["id"]:r["chosen"] for r in rows},"source")
        keys=[(r,t) for r in rows for t in ["skip"]+pool(ref[r["id"]]["state"])]
        plain=inspect(a.lean,source,keys,audit=True)
        full=inspect(a.lean,source,[(r,t+"\n"+RESIDUAL) for r,t in keys],audit=True)
        grouped={r["id"]:dict(id=r["id"],family=f,source_line=r["line"],
                            state=ref[r["id"]]["state"],trials=[]) for r in rows}
        for (r,t),b,o in zip(keys,plain,full,strict=True):
            rr=grouped[r["id"]]
            if o["state"]!=rr["state"] or b["state"]!=rr["state"]:
                raise ValueError("state drift")
            rr["trials"].append(dict(prefix=t,application=b["label"],close=o["label"]=="closed"))
        all_rows.extend(grouped.values())
    def flags(r):
        b,*t=r["trials"]
        return (b["close"], bool(t and t[0]["close"]),any(x["close"] for x in [b,*t]),
                any(x["application"] in {"closed","progressed"} for x in t))
    metrics={n:sum(flags(r)[i] for r in all_rows) for i,n in enumerate(
        ("direct_closes","first_routed_closes","oracle_closes","any_verified_routed_progress"))}
    result=dict(goals=len(all_rows),mathlib_rev=REV,source_sha256=sources,
                extra_oracle_ids=[r["id"] for r in all_rows if flags(r)[2] and not flags(r)[0]],
                **metrics)
    a.out.mkdir(parents=True,exist_ok=True)
    write(a.out/"scoped-cardinality.json",all_rows)
    write(a.out/"scoped-cardinality-summary.json",result)
    print(result,flush=True)


if __name__=="__main__":
    main()

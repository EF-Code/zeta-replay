"""Post-hoc proof attribution on two previously scored misses."""
import argparse
from pathlib import Path
import re
import time
from zipfile import ZipFile

from . import textbook_equal as eq
from . import textbook_transfer as tb

NAMES = {213: "Dummit_Foote_exercise_1_1_15",
         234: "Dummit_Foote_exercise_4_4_8a_corrected"}
CONTROLS = {
    213: {
        "oracle_names_without_induction": """first
  | (simp only [List.reverse_cons, List.map_append, List.prod_append, List.prod_cons]; done)
  | (grind [List.reverse_cons, List.map_append, List.prod_append, List.prod_cons]; done)""",
        "induction_and_plain_simp": "induction as <;> simp_all",
    },
    234: {
        "oracle_name_without_transport": """first
  | (simp only [Subgroup.map_subgroupOf_eq_of_le]; done)
  | (grind [Subgroup.map_subgroupOf_eq_of_le]; done)""",
        "root_goal_instance": "infer_instance",
        "normalize_before_instance": "rw [← Subgroup.map_subgroupOf_eq_of_le hHK]\ninfer_instance",
    },
}


def ground(archive, index, row):
    data = archive.read(f"proofnet_verified_gt/proofnet-{index}.lean")
    clean = tb.COMMENTS.sub("", data.decode())
    name = NAMES[index]
    found = re.search(rf"(?m)^theorem {name}([\s\S]*)\Z", clean)
    if not found:
        raise ValueError("reference missing")
    statement, proof = found[1].split(":= by", 1)
    if " ".join(statement.split()) != " ".join(row["statement"].split()):
        raise ValueError("archived proof has a different proposition")
    body = "\n".join(line[2:] for line in proof.strip("\n").splitlines()
                     if line.strip() and not line.lstrip().startswith("--"))
    return data, body


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--proofnet",required=True,type=Path)
    p.add_argument("--lean",required=True)
    p.add_argument("--out",required=True,type=Path)
    a=p.parse_args()
    root=a.proofnet.resolve()
    rows={r["case"]:r for r in eq.get_rows(root)}
    archive_path=root/"data/archive/proofnet-verified_gt-4.28.zip"
    rows_out=[]
    with ZipFile(archive_path) as archive:
        for index in NAMES:
            case=f"proofnet-{index}"
            row=rows[case]
            original,reference=ground(archive,index,row)
            result={}
            for key,tactic in dict(archived_reference=reference,**CONTROLS[index]).items():
                start=time.monotonic()
                script=tb.render(row,tactic)
                x=tb.check(a.lean,root,script,True)
                out=dict(state=x["state"], wall_seconds=round(time.monotonic()-start,4),
                         script_sha256=tb.digest(script.encode()))
                if x["state"]=="proved":
                    independent=tb.check(a.lean,root,script,True)
                    out.update(axioms=x["axioms"],independent_replay=independent["state"])
                    if independent["state"]!="proved" or independent["axioms"]!=x["axioms"]:
                        out["state"]="verification_disagreed"
                else:
                    out["first_error"]=[m[:160] for level,m in x.get("messages",()) if level=="error"][:1]
                if key!="archived_reference":
                    out["tactic"]=tactic
                result[key]=out
            rows_out.append(dict(case=case,archive_entry_sha256=tb.digest(original), tests=result))
            tb.dump(a.out,dict(status="post-hoc attribution only",archive_sha256=tb.digest(archive_path.read_bytes()),rows=rows_out))
            print(case,{k:v["state"] for k,v in result.items()},flush=True)


if __name__=="__main__":
    main()


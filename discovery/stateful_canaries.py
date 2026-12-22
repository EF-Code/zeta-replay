"""Independent controlled snapshot and failure-cache canaries (not ProofNet)."""
import argparse,json,os
from pathlib import Path
from discovery.stateful_textbook import attempt,run_lean,plain_src,audit,dump

CASES=[
 {"name":"conjunction_shared","row":{"prelude":"import Lean","statement":"(p q : Prop) (hp : p) (hq : q) : p ∧ q"},
  "plans":[["intros","constructor","all_goals rfl"],["intros","constructor","all_goals assumption"]],"truth":True,"cap":20},
 {"name":"conjunction_tight","row":{"prelude":"import Lean","statement":"(p q : Prop) (hp : p) (hq : q) : p ∧ q"},
  "plans":[["intros","constructor","all_goals rfl"],["intros","constructor","all_goals assumption"]],"truth":True,"cap":5},
 {"name":"three_branch_conjunction","row":{"prelude":"import Lean","statement":"(p q r : Prop) (hp : p) (hq : q) (hr : r) : p ∧ q ∧ r"},
  "plans":[["intros","constructor","all_goals rfl"],["intros","constructor","all_goals (first | assumption | rfl)"],["intros","constructor","all_goals (first | assumption | constructor <;> assumption)"]],"truth":True,"cap":30},
 {"name":"failed_prefix","row":{"prelude":"import Lean","statement":"(p : Prop) (h : p) : p"},
  "plans":[["intros","rw [Nat.add_comm]","rfl"],["intros","rw [Nat.add_comm]","assumption"],["intros","assumption"]],"truth":True,"cap":20},
 {"name":"forward_specialization","row":{"prelude":"import Lean\ntheorem zr_local_lemma (n : Nat) (_ : n > 0) : ∃ y : Nat, y = n := by exact ⟨n,rfl⟩","statement":"(n : Nat) (h : n > 0) : ∃ y : Nat, y = n"},
  "plans":[["zr_forward zr_local_lemma","exact zr_fact"]],"truth":True,"cap":20},
 {"name":"false_control","row":{"prelude":"import Lean","statement":": False"},
  "plans":[["intro","assumption"],["rfl"],["trivial"]],"truth":False,"cap":20},
]

def main():
 p=argparse.ArgumentParser();p.add_argument("--lean",type=Path,required=True);p.add_argument("--modules",type=Path,required=True);p.add_argument("--out",type=Path,required=True);a=p.parse_args()
 a.out.mkdir(parents=True,exist_ok=True);env=os.environ.copy();env["LEAN_PATH"]=str(a.modules)+":"+env.get("LEAN_PATH","")
 lean=str(a.lean.resolve())
 assert not audit(run_lean(lean,a.out,env,plain_src({"prelude":"import Lean","statement":": False"},["sorry"])))
 rows=[]
 for c in CASES:
    arms={label:attempt(c["row"],c["plans"],k,lean,a.out,env,c["cap"],dead) for label,k,dead in [("restart",0,False),("snapshots",2,False),("snapshots_and_failed",2,True)]}
    assert not any(v["proved"] for v in arms.values()) if not c["truth"] else arms["snapshots"]["proved"]
    rows.append({**c,"arms":arms})
    print(c["name"],[(k,v["proved"],v["stats"] and v["stats"]["actions"]) for k,v in arms.items()],flush=True)
 dump(a.out/"canaries.json",rows)
if __name__=="__main__":main()

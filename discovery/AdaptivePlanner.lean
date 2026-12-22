import RecursivePlanner
import Lean.Meta.Tactic.LibrarySearch

open Lean Meta Elab Tactic
open ZetaRecursivePlanner

/-- Retrieve a candidate from Lean's native discrimination tree at the
    CURRENT goal, not the original theorem statement. This is a deliberate
    reuse of Lean's existing library-search candidate provider. -/
elab "zr_native_apply " idx:num : tactic => do
  let g ← getMainGoal
  g.withContext do
    let target ← instantiateMVars (← g.getType)
    let candidates ← LibrarySearch.libSearchFindDecls target
    let candidates := candidates.filter fun (name, _) => !name.toString.startsWith "_" && !name.isInternal
    let some (name, mod) := candidates[idx.getNat]? | throwError "zr_native_apply: no candidate"
    let lemma ← LibrarySearch.mkLibrarySearchLemma name mod
    let goals ← g.apply lemma
    replaceMainGoal goals

namespace ZetaAdaptivePlanner

def run (names : Array String) (cap depth bankCap : Nat) (path : String) : TacticM Unit := do
  let root ← Tactic.saveState
  let count ← IO.mkRef ({used := 0}:Counter)
  let bank ← IO.mkRef (#[] : Array LemmaEntry)
  let start ← IO.getNumHeartbeats
  -- Static and dynamic premises are independent lanes. Query current
  -- goal only when a candidate action is attempted, inside the same cap.
  let actions := #["assumption","rfl","omega","simp_all","constructor","intro","exact?"] ++
    (List.range 6).toArray.map (fun i => s!"zr_native_apply {i}") ++
    (actionPool names).filter (fun x => !(#["assumption","rfl","omega","simp_all","constructor","intro","exact?"].contains x))
  let result ← solve actions depth cap start count bank bankCap [] 0
  let c ← count.get
  let fields := [("actions",toJson c.used),("backtracks",toJson c.backtracks),("peak_saved",toJson c.maxSaved),
    ("heartbeats_raw",toJson ((← IO.getNumHeartbeats)-start)),("harvests",toJson c.harvests),("hits",toJson c.hits),("rejected_hits",toJson c.rejectedHits),("peak_bank",toJson c.maxBank)]
  match result with
  | some tree =>
    IO.FS.writeFile path (Json.mkObj (fields ++ [("proved_candidate",toJson true),("script",toJson (render tree))])).compress
  | none =>
    root.restore
    IO.FS.writeFile path (Json.mkObj (fields ++ [("proved_candidate",toJson false),("script",toJson ([] : List String))])).compress
    throwError "ZetaAdaptivePlanner: exhausted known search budget"

end ZetaAdaptivePlanner

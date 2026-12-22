import ProofBridge
open Lean Meta Elab Tactic

namespace ZetaRecursivePlanner

inductive Tree where
  | node (action : String) (children : List Tree) : Tree
  deriving Inhabited, Repr

partial def render (t : Tree) : List String :=
  match t with
  | .node action [] => [action]
  | .node action [one] => action :: render one
  | .node action children =>
      action :: children.flatMap fun child =>
        match render child with
        | [] => []
        | first :: rest => ("· " ++ first) :: rest.map (fun l => "  " ++ l)

structure Counter where
  used : Nat := 0
  backtracks : Nat := 0
  maxSaved : Nat := 0
  harvests : Nat := 0
  hits : Nat := 0
  rejectedHits : Nat := 0
  maxBank : Nat := 0

structure LemmaEntry where
  key : String
  proof : Expr
  recipe : Tree

/-- Search-local nonsemantic loop guard. This is only a pruning heuristic;
    a matching key does not establish theorem equivalence. -/
def goalKey (goal : MVarId) : TacticM String := goal.withContext do
  let t ← instantiateMVars (← goal.getType)
  let mut locals : Array String := #[]
  for d in ← getLCtx do
    let ty ← instantiateMVars d.type
    let val ← d.value?.mapM instantiateMVars
    locals := locals.push s!"{d.fvarId.name}|{reprStr ty}|{reprStr val}"
  return reprStr t ++ reprStr locals

def actionPool (names : Array String) : Array String :=
  #["assumption","rfl","omega","simp_all","exact?",
    "intro","constructor","zr_local_witness 0","zr_local_witness 1"] ++
  names.flatMap (fun n => #["apply "++n, "rw ["++n++"]", "rw [← "++n++"]", "zr_forward "++n]) ++
  #["solve_by_elim","grind"]

partial def solve (actions : Array String) (depth cap startHb : Nat)
    (count : IO.Ref Counter) (bank : IO.Ref (Array LemmaEntry)) (bankCap : Nat) (ancestors : List String) (level : Nat) : TacticM (Option Tree) := do
  let gs ← getUnsolvedGoals
  let [goal] := gs | return none
  let key ← goalKey goal
  if ancestors.contains key then return none
  let entry ← Tactic.saveState
  if bankCap > 0 then
    let entries ← bank.get
    if let some hit := entries.find? (fun e => e.key == key) then
      let okay ← try
        goal.withContext do
          let ty ← inferType hit.proof
          if !hit.proof.hasExprMVar && (← isDefEq ty (← goal.getType)) then
            goal.assign hit.proof
            setGoals []
            return true
          return false
      catch _ => pure false
      if okay then
        count.modify (fun c => {c with hits := c.hits+1})
        bank.modify (fun xs => (xs.filter (fun e => e.key != key)).push hit)
        return some hit.recipe
      entry.restore
      count.modify (fun c => {c with rejectedHits := c.rejectedHits+1})
  count.modify (fun c => {c with maxSaved := max c.maxSaved (level+1)})
  for action in actions do
    let spent := (← IO.getNumHeartbeats) - startHb
    if (← count.get).used ≥ cap || spent ≥ 200000*1000 then break
    entry.restore
    count.modify (fun c => {c with used := c.used+1})
    let mut okay := true
    try
      withTheReader Core.Context (fun ctx => {ctx with maxHeartbeats := min (12000*1000) (200000*1000-spent)}) do
        Core.withCurrHeartbeats do
          withoutRecover (evalTactic (← ZetaProofSearch.parseAction action))
    catch _ =>
      okay := false
    if !okay then
      count.modify (fun c => {c with backtracks := c.backtracks+1})
      continue
    let goals ← getUnsolvedGoals
    if goals.isEmpty then
      let recipe := Tree.node action []
      if bankCap > 0 then
        let proof ← instantiateMVars (.mvar goal)
        if !proof.hasExprMVar then
          bank.modify fun xs =>
            let ys := (xs.filter (fun e => e.key != key)).push {key,proof,recipe}
            if ys.size > bankCap then ys.extract 1 ys.size else ys
          let bankSize := (← bank.get).size
          count.modify (fun c => {c with harvests := c.harvests+1,maxBank := max c.maxBank bankSize})
      return some recipe
    if depth == 0 || goals.length > 3 then
      count.modify (fun c => {c with backtracks := c.backtracks+1})
      continue
    let mut children : List Tree := []
    let mut complete := true
    for g in goals do
      if ← g.isAssigned then
        -- A sibling may instantiate this goal. Keep the proof script honest:
        -- branch count is then ambiguous, so backtrack rather than omit it.
        complete := false
        break
      setGoals [g]
      let result ← solve actions (depth-1) cap startHb count bank bankCap (key::ancestors) (level+1)
      match result with
      | none => complete := false; break
      | some tree => children := children ++ [tree]
    if complete then
      setGoals []
      let recipe := Tree.node action children
      if bankCap > 0 then
        let proof ← instantiateMVars (.mvar goal)
        if !proof.hasExprMVar then
          bank.modify fun xs =>
            let ys := (xs.filter (fun e => e.key != key)).push {key,proof,recipe}
            if ys.size > bankCap then ys.extract 1 ys.size else ys
          let bankSize := (← bank.get).size
          count.modify (fun c => {c with harvests := c.harvests+1,maxBank := max c.maxBank bankSize})
      return some recipe
    count.modify (fun c => {c with backtracks := c.backtracks+1})
  entry.restore
  return none

def run (names : Array String) (cap depth bankCap : Nat) (path : String) : TacticM Unit := do
  let root ← Tactic.saveState
  let count ← IO.mkRef ({ used := 0 } : Counter)
  let start ← IO.getNumHeartbeats
  let bank ← IO.mkRef (#[] : Array LemmaEntry)
  let result ← solve (actionPool names) depth cap start count bank bankCap [] 0
  let c ← count.get
  let fields := [("actions",toJson c.used),("backtracks",toJson c.backtracks),("peak_saved",toJson c.maxSaved),
    ("heartbeats_raw",toJson ((← IO.getNumHeartbeats)-start)),("harvests",toJson c.harvests),("hits",toJson c.hits),("rejected_hits",toJson c.rejectedHits),("peak_bank",toJson c.maxBank)]
  match result with
  | some tree =>
    let script := render tree
    IO.FS.writeFile path (Json.mkObj (fields ++ [("proved_candidate",toJson true),("script",toJson script)])).compress
    logInfo m!"ZR_RECURSIVE {c.used} {c.backtracks} {c.maxSaved}"
  | none =>
    root.restore
    IO.FS.writeFile path (Json.mkObj (fields ++ [("proved_candidate",toJson false),("script",toJson ([] : List String))])).compress
    throwError "ZetaRecursivePlanner: budget exhausted or no proof"

end ZetaRecursivePlanner

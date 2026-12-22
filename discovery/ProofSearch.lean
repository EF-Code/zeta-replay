import Lean

open Lean Meta Elab Tactic

namespace ZetaProofSearch

/-- A path of action identifiers is an exact replay prefix within one fixed
    elaborated theorem. The root state is retained separately. We deliberately
    do not equate goals using pretty-printed text or an alpha hash. -/
structure Entry where
  path : Array Nat
  state : Tactic.SavedState

structure Stats where
  actions : Nat := 0
  plans : Nat := 0
  saves : Nat := 0
  restores : Nat := 0
  maxSaved : Nat := 0
  skipped : Nat := 0
  failedPrefixes : Nat := 0
  winner : Nat := 0
  depth : Nat := 0
  goalDigests : Array UInt64 := #[]

def isPrefix (a b : Array Nat) : Bool :=
  a.size ≤ b.size && (List.range a.size).all (fun i => a[i]! == b[i]!)

/-- Diagnostic only: raw elaborated expressions, local declarations and
    metavariable identities. A digest is not an equivalence proof and is never
    used as a cache key. -/
def stateDigest : TacticM UInt64 := do
  let mut chunks : Array String := #[]
  for g in ← getUnsolvedGoals do
    let loc ← g.withContext do
      let target ← instantiateMVars (← g.getType)
      let mut context : Array String := #[]
      for d in ← getLCtx do
        let ty ← instantiateMVars d.type
        let value ← d.value?.mapM instantiateMVars
        context := context.push s!"{d.fvarId.name}|{d.userName}|{reprStr d.binderInfo}|{reprStr ty}|{reprStr value}"
      pure s!"{g.name}|{reprStr target}|{reprStr context}"
    chunks := chunks.push loc
  pure (hash (reprStr chunks))

def parseAction (text : String) : TacticM (TSyntax `tactic) := do
  match Parser.runParserCategory (← getEnv) `tactic text with
  | .ok stx => pure ⟨stx⟩
  | .error msg => throwError "ZetaReplay action parse: {msg}"

def emit (s : Stats) : TacticM Unit := do
  logInfo m!"ZR_STATS {s.actions} {s.plans} {s.saves} {s.restores} {s.maxSaved} {s.skipped} {s.failedPrefixes} {s.winner} {s.depth}"
  logInfo m!"ZR_GOAL_DIGESTS {reprStr s.goalDigests}"

/-- Execute a frozen plan slate with bounded snapshots, without admitting goals.
    Slots=0 is independent root replay. Failed prefixes may be memoized only
    in the explicit deadCache ablation. The cache lives within this tactic,
    not across theorems or environments. A final successful path is independently
    replayed as ordinary tactics by the Python runner. -/
def run (actions : Array (TSyntax `tactic)) (plans : Array (Array Nat))
    (slots cap : Nat) (deadCache : Bool := false) : TacticM Unit := do
  let root ← Tactic.saveState
  let mut cache : Array Entry := #[]
  let mut dead : Array (Array Nat) := #[]
  let mut s : Stats := {}
  let mut solved := false
  for j in [:plans.size] do
    if s.actions ≥ cap || solved then break
    let plan := plans[j]!
    s := {s with plans := s.plans + 1}
    if deadCache && dead.any (fun e => isPrefix e plan) then
      s := {s with failedPrefixes := s.failedPrefixes + 1}
      continue
    let mut best : Option Entry := none
    for entry in cache do
      if isPrefix entry.path plan && entry.path.size > (best.map (·.path.size)).getD 0 then
        best := some entry
    let mut fromIdx := 0
    match best with
    | some e =>
      e.state.restore
      fromIdx := e.path.size
      s := {s with restores := s.restores + 1, skipped := s.skipped + fromIdx}
      cache := (cache.filter (fun x => x.path != e.path)).push e
    | none => root.restore
    for i in [fromIdx:plan.size] do
      if s.actions ≥ cap then break
      if (← getUnsolvedGoals).isEmpty then
        solved := true; s := {s with winner := j, depth := i}; break
      s := {s with actions := s.actions + 1}
      let path := plan.extract 0 (i+1)
      let mut ok := true
      let mut reliableFailure := true
      try
        withoutRecover (evalTactic actions[plan[i]!]!)
      catch e =>
        ok := false
        let msg ← e.toMessageData.toString
        if (msg.splitOn "heartbeats").length > 1 || (msg.splitOn "recursion depth").length > 1 || (msg.splitOn "timeout").length > 1 then
          reliableFailure := false
      if !ok then
        if deadCache && reliableFailure then dead := dead.push path
        break
      let gs ← getUnsolvedGoals
      s := {s with goalDigests := s.goalDigests.push (← stateDigest)}
      if gs.isEmpty then
        solved := true; s := {s with winner := j, depth := i+1}; break
      if slots > 0 && i+1 < plan.size &&
          (plans.extract (j+1) plans.size).any (fun p => p.size > path.size && isPrefix path p) then
        let state ← Tactic.saveState
        cache := (cache.filter (fun x => x.path != path)).push {path, state}
        if cache.size > slots then cache := cache.extract 1 cache.size
        s := {s with saves := s.saves + 1, maxSaved := max s.maxSaved cache.size}
  if solved then
    emit s
  else
    root.restore
    emit s
    throwError "ZetaReplay: no complete proof within the frozen budget"

end ZetaProofSearch

namespace ZetaProofSearch

/-- Controlled forward specialization: bind explicit parameters of a library
    theorem with local terms by definitional equality, then synthesize ground
    typeclass parameters. Never guess new axioms or leave unsolved metavariables. -/
partial def specialize (fn : Expr) (args : Array Expr) (binders : Array BinderInfo)
    (locals : Array Expr) (i : Nat) (fuel : IO.Ref Nat) : MetaM (Option Expr) := do
  if (← fuel.get) == 0 then return none
  fuel.modify (· - 1)
  if i == args.size then
    for j in [:args.size] do
      let a ← instantiateMVars args[j]!
      if a.isMVar && binders[j]!.isInstImplicit then
        let ty ← instantiateMVars (← inferType a)
        if !ty.hasExprMVar then
          if let some instanceTerm ← synthInstance? ty then
            a.mvarId!.assign instanceTerm
    let result ← instantiateMVars (mkAppN fn args)
    if result.hasExprMVar then return none
    let ty ← instantiateMVars (← inferType result)
    if ty.hasExprMVar || !(← isProp ty) then return none
    return some result
  let a ← instantiateMVars args[i]!
  if !a.isMVar || !binders[i]!.isExplicit then
    return ← specialize fn args binders locals (i+1) fuel
  for localTerm in locals do
    let saved ← Meta.saveState
    if ← isDefEq a localTerm then
      if let some r ← specialize fn args binders locals (i+1) fuel then return some r
    saved.restore
  return none

end ZetaProofSearch

elab "zr_forward " name:ident : tactic => do
  let decl ← resolveGlobalConstNoOverload name
  let goal ← getMainGoal
  goal.withContext do
    let fn ← mkConstWithFreshMVarLevels decl
    let (args, binders, _) ← forallMetaTelescopeReducing (← inferType fn)
    if args.size > 18 then throwError "zr_forward: premise arity too high"
    let mut locals := #[]
    for d in ← getLCtx do
      if !d.isImplementationDetail then locals := locals.push d.toExpr
    let fuel ← IO.mkRef (128 : Nat)
    let some proof ← ZetaProofSearch.specialize fn args binders locals 0 fuel
      | throwError "zr_forward: no ground specialization"
    let ty ← inferType proof
    let g ← goal.assert `zr_fact ty proof
    let (_, g') ← g.intro1P
    replaceMainGoal [g']

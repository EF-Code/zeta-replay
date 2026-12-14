import Lean

open Lean Meta Elab Tactic Term

namespace ZetaReplay

private def MAX_STATES : Nat := 128
private def MAX_FACTS : Nat := 8
private def MAX_BINDERS : Nat := 12

/-- Enumerate a small prefix of closed instances of one supplied declaration.
    Candidates come only from the local context and typeclass synthesis.
    Type and proposition parameters are inferred from later arguments. -/
private partial def search (candidateDecl : Expr) (args : Array Expr) (infos : Array BinderInfo)
    (locals : Array Expr) (i : Nat) (limit : Nat) :
    StateRefT (Nat × Array Expr) MetaM Unit := do
  let (visited, found) ← get
  if visited >= MAX_STATES || found.size >= limit then return
  set (visited + 1, found)
  if i == args.size then
    for j in [:args.size] do
      if infos[j]!.isInstImplicit then
        let current ← instantiateMVars args[j]!
        if current.isMVar then
          let instanceType ← instantiateMVars (← inferType current)
          if instanceType.hasExprMVar then return
          let some instanceProof ← synthInstance? instanceType | return
          unless ← isDefEq current instanceProof do return
    let proof ← instantiateMVars (mkAppN candidateDecl args)
    let conclusion ← instantiateMVars (← inferType proof)
    if !proof.hasMVar && !conclusion.hasMVar && (← isProp conclusion) then
      modify fun (count, seen) => (count, if seen.contains proof then seen else seen.push proof)
    return
  let arg := args[i]!
  let val ← instantiateMVars arg
  if !val.isMVar then
    search candidateDecl args infos locals (i + 1) limit
    return
  if infos[i]!.isInstImplicit then
    -- A later term may determine the instance type. Resolve instances only
    -- after all non-instance argument choices have been explored.
    let saved ← getMCtx
    search candidateDecl args infos locals (i + 1) limit
    setMCtx saved
    return
  -- Try inferring data and predicate parameters from later proof
  -- arguments before enumerating explicit witnesses. Restore failed choices.
  let ty ← instantiateMVars (← inferType arg)
  if !(← isProp ty) || infos[i]!.isImplicit || infos[i]!.isStrictImplicit then
    let saved ← getMCtx
    search candidateDecl args infos locals (i + 1) limit
    setMCtx saved
  let mut tried := 0
  for fact in locals.reverse[:40] do
    let (count, seen) ← get
    if count >= MAX_STATES || seen.size >= limit || tried >= MAX_FACTS then break
    let saved ← getMCtx
    if ← isDefEq arg fact then
      tried := tried + 1
      search candidateDecl args infos locals (i + 1) limit
    setMCtx saved

elab "zr_forward " candidateDecl:ident " as " fact:ident " candidate " idx:num : tactic =>
  liftMetaTactic1 fun goal => goal.withContext do
    let lemmaName ← realizeGlobalConstNoOverloadWithInfo candidateDecl
    let expr ← mkConstWithFreshMVarLevels lemmaName
    let (args, infos, _) ← forallMetaTelescopeReducing (← inferType expr)
    if args.size > MAX_BINDERS then throwError "supplied lemma exceeds binder limit"
    let locals := (← getLCtx).getFVarIds.map mkFVar
    let (_, (_, proofs)) ← (search expr args infos locals 0 (min (idx.getNat + 1) 4)).run (0, #[])
    let some proof := proofs[idx.getNat]?
      | throwError "no closed specialization at candidate {idx.getNat}"
    let (_, next) ← goal.note fact.getId proof
    return next

end ZetaReplay

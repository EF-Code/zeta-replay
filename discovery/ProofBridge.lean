import ProofSearch
open Lean Meta Elab Tactic

/-- Choose an existential witness by local type compatibility rather than a
    memorized identifier. The index is part of the frozen search policy. -/
elab "zr_local_witness " idx:num : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let target ← whnf (← goal.getType)
    unless target.isAppOfArity `Exists 2 do throwError "zr_local_witness: goal not existential"
    let args := target.getAppArgs
    let ty := args[0]!
    let mut candidates : Array Expr := #[]
    for d in ← getLCtx do
      if !d.isImplementationDetail then
        let save ← Meta.saveState
        if ← isDefEq d.type ty then candidates := candidates.push d.toExpr
        save.restore
    let some witness := candidates[idx.getNat]? | throwError "zr_local_witness: no matching local"
    let fn ← mkConstWithFreshMVarLevels `Exists.intro
    let goalType ← inferType fn
    let (mvars, _, _) ← forallMetaTelescopeReducing goalType
    -- Exists.intro has its implicit type and predicate, witness, then proof.
    unless mvars.size == 4 do throwError "zr_local_witness: unexpected constructor shape"
    unless ← isDefEq mvars[0]! ty do throwError "zr_local_witness: type mismatch"
    unless ← isDefEq mvars[1]! args[1]! do throwError "zr_local_witness: predicate mismatch"
    unless ← isDefEq mvars[2]! witness do throwError "zr_local_witness: witness mismatch"
    let proof := mvars[3]!
    let ex ← instantiateMVars (mkAppN fn mvars)
    goal.assign ex
    replaceMainGoal [proof.mvarId!]

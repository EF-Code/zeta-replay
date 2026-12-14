import StateSearch

open Lean Meta Elab Tactic

namespace ZetaReplay

private partial def resultType : Expr → Expr
  | .forallE _ _ body _ => resultType body
  | e => e

private def informative (n : Name) : Bool :=
  !([ `Eq, `HEq, `And, `Or, `Not, `Iff, `Exists, `ExistsUnique, `True, `False,
      `OfNat.ofNat, `instOfNatNat, `LE.le, `LT.lt, `Membership.mem,
      `HAdd.hAdd, `HMul.hMul, `HSMul.hSMul, `OfScientific.ofScientific,
      `Nat, `Int, `Bool, `Prod, `SetLike.coe, `SetLike.instCoeTC ] : List Name).contains n

private def features (e : Expr) : Array Name :=
  e.getUsedConstants.filter informative

private def overlap (xs ys : Array Name) : Nat :=
  xs.foldl (fun n x => if ys.contains x then n + 1 else n) 0

/-- Rank already accessible theorem declarations by symbols in the type,
    not reference proofs, manual hints, or target benchmark identities. -/
elab "zr_retrieved_search" : tactic => do
  evalTactic (← `(tactic| intros))
  let goal ← getMainGoal
  let candidates ← goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    let targetSymbols := features target
    let mut contextSymbols : Array Name := #[]
    for fvar in (← getLCtx).getFVarIds do
      let syms := features (← instantiateMVars (← fvar.getType))
      for s in syms do
        if !contextSymbols.contains s then contextSymbols := contextSymbols.push s
    let env ← getEnv
    let mut ranked : Array (Int × Name) := #[]
    for (name, info) in env.constants do
      match info with
      | .thmInfo thm =>
        if name.isInternalOrNum || (env.getModuleIdxFor? name).isNone then continue
        let result := features (resultType thm.type)
        let hits := overlap targetSymbols result
        if hits == 0 then continue
        let all := features thm.type
        let contexts := overlap contextSymbols all
        let weight := (8 * hits + min 12 contexts : Nat)
        let score := Int.ofNat weight - Int.ofNat (result.size - hits)
        ranked := ranked.push (score, name)
      | _ => continue
    return (ranked.qsort fun (s, a) (t, b) =>
      s > t || (s == t && a.toString < b.toString)).take 5
  let some (_, top) := candidates[0]? | throwError "zr-retrieval: no matching accessible theorem"
  logInfo m!"zr-retrieval top={(candidates.toList.map fun p => p.2.toString)}"
  let name := mkIdent top
  evalTactic (← `(tactic| zr_search $name))

end ZetaReplay

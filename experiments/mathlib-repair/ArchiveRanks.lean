module
public meta import Lean

open Lean Meta Elab Tactic

private meta partial def conclusion (e : Expr) : Expr :=
  match e with
  | .forallE _ _ b _ => conclusion b
  | _ => e

private meta def atoms (n : Name) : List String :=
  (((n.toString.splitOn ".").getLastD "").splitOn "_").map String.toLower

private meta def informative (n : Name) : Bool :=
  !( [`Eq, `Iff, `And, `Or, `Not, `True, `False, `LE.le, `LT.lt, `Membership.mem,
      `Nat, `Int, `OfNat.ofNat, `Finset].contains n)

private meta def choose (rows : Array (Int × Name)) : Array String :=
  ((rows.qsort fun (x, a) (y, b) => x > y || (x == y && a.toString < b.toString)).take 6).map
    (fun (_, n) => n.toString)

private meta def archiveRank (includePublic : Bool) : TacticM Unit := do
  let goal ← getMainGoal
  goal.withContext do
    let env ← getEnv
    let target ← instantiateMVars (← goal.getType)
    let shape := conclusion target
    let names := shape.getUsedConstants.filter informative
    let rel := shape.getAppFn.constName?
    let words := (names.toList.flatMap atoms).eraseDups.filter (fun s => s.length >= 3)
    let mut lexical : Array (Int × Name) := #[]
    let mut typed : Array (Int × Name) := #[]
    let mut size : Nat := 0
    for (n, info) in env.constants do
      if !n.isInternalOrNum && (`Finset).isPrefixOf n && (env.getModuleIdxFor? n).isSome then
        let type? ← match info with
          | .thmInfo thm => pure (some thm.type)
          | .axiomInfo thm =>
            if includePublic && !thm.isUnsafe && (← isProp thm.type) then pure (some thm.type) else pure none
          | _ => pure none
        if let some type := type? then
          size := size + 1
          let w := (atoms n).eraseDups.filter (fun s => s.length >= 3)
          let l := (w.filter words.contains).length
          -- Zero-score candidates remain visible, in deterministic name order.
          lexical := lexical.push (Int.ofNat (16 * l) - Int.ofNat (w.length - l), n)
          let rhs := conclusion type
          let rhsNames := rhs.getUsedConstants.filter informative
          let s := (rhsNames.filter names.contains).size
          let t := if rel.isSome && rel == rhs.getAppFn.constName? then 4 else 0
          typed := typed.push (Int.ofNat (16 * s + t) - Int.ofNat (rhsNames.size - s), n)
    logInfo m!"zr-archive-json {(Json.mkObj [("pool", toJson size), ("lexical", toJson (choose lexical)), ("typed", toJson (choose typed))]).compress}"

elab "zr_archive_rank" : tactic => archiveRank true
elab "zr_archive_rank_thminfo" : tactic => archiveRank false

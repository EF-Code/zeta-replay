module
public meta import Lean

open Lean Meta Elab Command

elab "#zr_direct_deps " id:ident : command => do
  let [decl] ← liftCoreM <| realizeGlobalConstWithInfos id
    | throwError "expected one theorem"
  let env ← getEnv
  let some (.thmInfo thm) := env.find? decl
    | throwError "expected visible theorem body: {decl}"
  let names := thm.value.getUsedConstants.toList.toArray.qsort
    (fun a b => a.toString < b.toString)
  let mut rows := #[]
  for n in names do
    let eligible ← liftTermElabM do
      match env.find? n with
      | some (.thmInfo _) => pure true
      | some (.axiomInfo info) => pure (!info.isUnsafe && (← isProp info.type))
      | _ => pure false
    let category :=
      if !eligible then "other_constant"
      else if n.isInternalOrNum then "internal"
      else if (env.getModuleIdxFor? n).isNone then "current_module"
      else if (`Finset).isPrefixOf n then "pool"
      else "outside_namespace"
    rows := rows.push (Json.mkObj [("name", toJson n.toString), ("category", toJson category)])
  logInfo m!"zr-deps-json {id.getId} {(toJson rows).compress}"

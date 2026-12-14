import Lean

open Lean Elab Command

namespace BridgeIndex

partial def constants (e : Expr) (acc : NameSet := {}) : NameSet :=
  match e with
  | .const n _ => acc.insert n
  | .app f x => constants x (constants f acc)
  | .lam _ t b _ | .forallE _ t b _ => constants b (constants t acc)
  | .letE _ t v b _ => constants b (constants v (constants t acc))
  | .mdata _ b | .proj _ _ b => constants b acc
  | _ => acc

partial def conclusion (e : Expr) : Expr :=
  match e with
  | .forallE _ _ b _ | .mdata _ b => conclusion b
  | _ => e

def allowed (n : Name) : Bool :=
  ["Nat.", "List.", "Option.", "Fin.", "Array.", "Prod.", "Sum."].any
    (fun p => n.toString.startsWith p)

def row (n : Name) (t : Expr) : Json :=
  let g := conclusion t
  Json.mkObj [("name", toJson n.toString),
    ("all", toJson ((constants t).toList.map Name.toString)),
    ("goal", toJson ((constants g).toList.map Name.toString))]

elab "zeta_bridge_export " path:str " for " vars:ident,* : command => do
  let env ← getEnv
  let mut entries := #[]
  for (n, entry) in env.constants.toList do
    if allowed n then
      if let .thmInfo val := entry then
        entries := entries.push (row n val.type)
  let mut queries := #[]
  for v in vars.getElems do
    match env.find? v.getId with
    | some (.defnInfo val) => queries := queries.push (row v.getId val.value)
    | _ => throwErrorAt v "expected a query definition"
  liftIO <| IO.FS.writeFile path.getString ((Json.mkObj
    [("entries", toJson entries), ("queries", toJson queries)]).compress)

end BridgeIndex

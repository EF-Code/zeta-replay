open Lean Elab Command

namespace ZetaLemmaIndex

partial def constantsOf (e : Expr) : List String :=
  match e with
  | .const n _ => [n.toString]
  | .app f x => constantsOf f ++ constantsOf x
  | .lam _ t b _ => constantsOf t ++ constantsOf b
  | .forallE _ t b _ => constantsOf t ++ constantsOf b
  | .letE _ t v b _ => constantsOf t ++ constantsOf v ++ constantsOf b
  | .mdata _ b => constantsOf b
  | .proj _ _ x => constantsOf x
  | _ => []

partial def conclusion (e : Expr) : Expr :=
  match e with
  | .forallE _ _ b _ => conclusion b
  | .mdata _ b => conclusion b
  | _ => e

def indexed (s : String) : Bool :=
  s.startsWith "List." || s.startsWith "Nat." || s.startsWith "Array."

def features (e : Expr) : List String :=
  ((constantsOf e).filter (fun s => indexed s || s == "Nat" || s == "Int")).eraseDups

end ZetaLemmaIndex

elab "zeta_export_index " path:str " for " vars:ident,* : command => do
  let env ← getEnv
  let mut rows := #[]
  for (name, entry) in env.constants.toList do
    if ZetaLemmaIndex.indexed name.toString then
      if let .thmInfo val := entry then
        let eq := ZetaLemmaIndex.conclusion val.type
        if eq.isAppOfArity `Eq 3 then
          let lhs := eq.getAppArgs[1]!
          if let .const head _ := lhs.getAppFn then
            rows := rows.push (Json.mkObj [
              ("name", toJson name.toString), ("head", toJson head.toString),
              ("lhs", toJson (ZetaLemmaIndex.features lhs))])
  let mut queries := #[]
  for var in vars.getElems do
    let n := var.getId
    match env.find? n with
    | some (.defnInfo val) =>
      queries := queries.push (n.toString, toJson (ZetaLemmaIndex.features val.value))
    | _ => throwErrorAt var "expected a definition"
  liftIO <| IO.FS.writeFile path.getString ((Json.mkObj [
    ("lemmas", toJson rows), ("queries", Json.mkObj queries.toList)]).compress)

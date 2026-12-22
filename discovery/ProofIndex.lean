import Lean
open Lean Elab Command

namespace ZetaProofIndex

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

def features (name : String) (type : Expr) : Json :=
  Json.mkObj [
    ("name", toJson name),
    ("whole", toJson (constantsOf type).eraseDups),
    ("conclusion", toJson (constantsOf (conclusion type)).eraseDups)
  ]

end ZetaProofIndex

elab "zr_export_index " path:str : command => do
  let env ← getEnv
  let handle ← IO.FS.Handle.mk path.getString IO.FS.Mode.write
  let mut count : Nat := 0
  for (name, entry) in env.constants.toList do
    if let .thmInfo val := entry then
      -- Only statement types; never access theorem bodies.
      let row := ZetaProofIndex.features name.toString val.type
      handle.putStrLn row.compress
      count := count+1
  logInfo m!"ZR_INDEX {count}"

elab "zr_export_query " path:str " for " name:ident : command => do
  let some decl := (← getEnv).find? name.getId | throwError "query not found"
  let row := ZetaProofIndex.features name.getId.toString decl.type
  liftIO <| IO.FS.writeFile path.getString row.compress

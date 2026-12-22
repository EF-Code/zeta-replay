import Lean
open Lean Meta Elab Command

namespace ZetaNeuralPremises

/-- Export the introduced theorem state, never its proof body. -/
def state (name : Name) (type : Expr) : MetaM Json :=
  forallTelescope type fun vars target => do
    let context ← vars.toList.mapM fun v => do
      let decl ← v.fvarId!.getDecl
      let ty ← ppExpr decl.type
      pure s!"{decl.userName} : {ty}"
    let goal ← ppExpr target
    pure <| Json.mkObj [
      ("name", toJson name.toString),
      ("context", toJson context),
      ("goal", toJson goal.pretty)
    ]

end ZetaNeuralPremises

elab "zr_export_states " path:str " for " names:str* : command => do
  let input := names.map (·.getString)
  let rows ← liftTermElabM do
    let env ← getEnv
    let mut rows := #[]
    for n in input do
      let name := n.toName
      if let some decl := env.find? name then
        rows := rows.push (← ZetaNeuralPremises.state name decl.type)
    pure rows
  liftIO <| IO.FS.writeFile path.getString (toJson rows).compress

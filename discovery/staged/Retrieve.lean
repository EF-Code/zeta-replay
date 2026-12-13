open Lean Meta Elab Tactic

namespace ZetaReplay.Staged

partial def collect (e : Expr) (s : NameSet := {}) : NameSet :=
  match e with
  | .const n _ => s.insert n
  | .app f a => collect a (collect f s)
  | .forallE _ a b _ => collect b (collect a s)
  | .lam _ a b _ => collect b (collect a s)
  | .mdata _ a => collect a s
  | .proj _ _ a => collect a s
  | _ => s

partial def conclusion : Expr → Expr
  | .forallE _ _ body _ => conclusion body
  | .mdata _ body => conclusion body
  | e => e

def useful (n : Name) : Bool :=
  let s := n.toString
  ["BitVec.", "List.", "Array.", "Nat.", "Int.", "Option.", "Bool.", "GetElem."].any (fun p : String => s.startsWith p)
    && !(s.endsWith ".inst")

def left (e : Expr) : Option Expr :=
  if e.isAppOfArity `Eq 3 then
    some (e.getAppArgs[1]!)
  else if e.isAppOfArity `Iff 2 then
    some (e.getAppArgs[0]!)
  else none

def choose (target : Expr) (env : Environment) (limit : Nat) : Array Name := Id.run do
  let targetNames := (collect target).toList.filter useful
  let mut rows : Array (Nat × Nat × String × Name) := #[]
  for (name, entry) in env.constants.toList do
    if useful name && !name.isInternal then
      if let .thmInfo val := entry then
        if let some lhs := left (conclusion val.type) then
          let symbols := (collect lhs).toList.filter useful
          let shared := symbols.filter targetNames.contains
          if shared.length ≥ 2 then
            rows := rows.push (shared.length, symbols.length, name.toString, name)
  let sorted := rows.qsort fun a b =>
    if a.1 != b.1 then a.1 > b.1
    else if a.2.1 != b.2.1 then a.2.1 < b.2.1
    else a.2.2.1 < b.2.2.1
  return (sorted.extract 0 limit).map fun row => row.2.2.2

elab "zr_retrieve " count:num : tactic => withMainContext do
  let names := choose (← getMainTarget) (← getEnv) count.getNat
  logInfo m!"ZR premises: {String.intercalate ", " (names.toList.map Name.toString)}"
  let terms : Array (TSyntax `Lean.Parser.Tactic.simpLemma) ← names.mapM fun n =>
    `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):term)
  unless terms.isEmpty do
    evalTactic (← `(tactic| try simp only [$terms,*]))

end ZetaReplay.Staged

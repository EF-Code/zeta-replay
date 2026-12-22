import Lean
open Lean Elab Tactic

/-- Parse model text as a single proof term, never as an environment command.
The caller also independently replays the original statement and audits axioms. -/
elab "zr_full_proof " code:str : tactic => do
  let body := "by\n" ++ String.intercalate "\n" ((code.getString.splitOn "\n").map ("  " ++ ·))
  match Parser.runParserCategory (← getEnv) `term body with
  | .error e => throwError "generated proof term parse failed: {e}"
  | .ok stx =>
    let proof : TSyntax `term := ⟨stx⟩
    withoutRecover (evalTactic (← `(tactic| exact $proof)))

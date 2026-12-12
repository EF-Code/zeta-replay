import Lean

open Lean Elab

def main (args : List String) : IO Unit := do
  for path in args do
    let source ← IO.FS.readFile path
    let (imports, _, diagnostics) ← parseImports source (some path)
    if diagnostics.hasErrors then
      for msg in diagnostics.toList do IO.eprintln (← msg.toString)
      throw (IO.userError s!"could not parse imports: {path}")
    IO.println <| (Json.mkObj [("path", toJson path),
      ("imports", toJson (imports.map (·.module.toString)))]).compress

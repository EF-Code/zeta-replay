import Lean

open Lean Elab

private def traceStep (source : String) (ctx : ContextInfo) (info : Info)
    (rows : Array Json) : IO (Array Json) := do
  let .ofTacticInfo ti := info | return rows
  let some decl := ctx.parentDecl? | return rows
  let some start := ti.stx.getPos? (canonicalOnly := true) | return rows
  let some stop := ti.stx.getTailPos? (canonicalOnly := true) | return rows
  if ti.goalsBefore.isEmpty || start.byteIdx >= stop.byteIdx then return rows
  let kind := ti.stx.getKind.toString
  if kind == "by" || kind == "Lean.Parser.Term.byTactic" ||
    ["tacticSeq", "tacticSeq1Indented", "tacticSeqBracketed", "tacticSeqIndentGt"].any
      (fun name => kind == ("Lean.Parser.Tactic." ++ name)) then
    return rows
  let before ← { ctx with mctx := ti.mctxBefore }.ppGoals ti.goalsBefore
  let after ← { ctx with mctx := ti.mctxAfter }.ppGoals ti.goalsAfter
  let tactic := (start.extract source stop).trimAscii.toString
  return rows.push <| Json.mkObj [
    ("declaration", toJson decl.toString), ("kind", toJson kind),
    ("start_byte", toJson start.byteIdx), ("end_byte", toJson stop.byteIdx),
    ("goal_before", toJson before.pretty), ("tactic", toJson tactic),
    ("goal_after", toJson after.pretty), ("remaining_goals", toJson ti.goalsAfter.length)]

unsafe def main (args : List String) : IO UInt32 := do
  let path :: mod :: output :: extra := args |
    throw (IO.userError "usage: lean --run Extract.lean SOURCE.lean MODULE OUTPUT.jsonl [--upstream]")
  if extra != [] && extra != ["--upstream"] then
    throw (IO.userError "unknown extraction option")
  let source ← IO.FS.readFile path
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let input := Parser.mkInputContext source path
  let (header, parser, messages) ← Parser.parseHeader input
  let opts := ({} : Options).setBool `Elab.async false
  let opts := if extra.isEmpty then opts else
    opts.setBool `autoImplicit false |>.setBool `relaxedAutoImplicit false
      |>.set `maxSynthPendingDepth 3 |>.setBool `pp.unicode.fun true
      |>.set `maxHeartbeats 200000
  let moduleName := mod.toName
  let (env, messages) ← processHeader header opts messages input (mainModule := moduleName)
  let state ← IO.processCommands input parser { Command.mkState env messages opts with infoState.enabled := true }
  let problems := state.commandState.messages.toList.filter fun m =>
    m.severity == .error || m.data.hasTag (· == `hasSorry)
  if !problems.isEmpty then
    for msg in problems do IO.eprintln (← msg.toString)
    return 1
  let rows ← state.commandState.infoState.trees.toArray.foldlM
    (fun acc tree => tree.foldInfoM (traceStep source) acc) #[]
  if rows.isEmpty then throw <| IO.userError s!"no tactic traces: {path}"
  IO.FS.writeFile output (String.intercalate "\n" (rows.toList.map Json.compress) ++ "\n")
  return 0

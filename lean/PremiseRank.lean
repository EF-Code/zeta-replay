import StateSearch

open Lean Meta Elab Tactic Command

namespace ZetaReplay

private partial def resultType : Expr → Expr
  | .forallE _ _ body _ => resultType body
  | e => e

private def informative (n : Name) : Bool :=
  !([ `Eq, `HEq, `And, `Or, `Not, `Iff, `Exists, `ExistsUnique, `True, `False,
      `OfNat.ofNat, `instOfNatNat, `LE.le, `LT.lt, `Membership.mem,
      `HAdd.hAdd, `HMul.hMul, `HSMul.hSMul, `OfScientific.ofScientific,
      `Nat, `Int, `Bool, `Prod, `SetLike.coe, `SetLike.instCoeTC ] : List Name).contains n

private def features (e : Expr) : Array Name :=
  e.getUsedConstants.filter informative

private def overlap (xs ys : Array Name) : Nat :=
  xs.foldl (fun n x => if ys.contains x then n + 1 else n) 0

private def eligible (env : Environment) (name : Name) : Bool :=
  !name.isInternalOrNum && (env.getModuleIdxFor? name).isSome

private def better (x y : Int × Name) : Bool :=
  x.1 > y.1 || (x.1 == y.1 && x.2.toString < y.2.toString)

private def finishRank (ranked : Array (Int × Name)) (limit : Nat := 5) : Array Name :=
  ((ranked.qsort better).take limit).map Prod.snd

/-- Maintain the exact sorted prefix after adding one observation. -/
private def pushBest (ranked : Array (Int × Name)) (limit : Nat)
    (pair : Int × Name) : Array (Int × Name) := Id.run do
  if limit == 0 then return #[]
  if ranked.size >= limit then
    if let some weakest := ranked.back? then
      if !better pair weakest then return ranked
  let mut pos := ranked.size
  while pos > 0 do
    let some previous := ranked[pos - 1]? | break
    if !better pair previous then break
    pos := pos - 1
  return ((ranked.extract 0 pos).push pair ++ ranked.extract pos ranked.size).take limit

private def score (targetSymbols contextSymbols : Array Name)
    (name : Name) (type : Expr) (cutoff : Option (Int × Name) := none) :
    Option (Int × Name) := do
  let result := features (resultType type)
  let hits := overlap targetSymbols result
  if hits == 0 then none else
    let penalty := Int.ofNat (result.size - hits)
    let best := Int.ofNat (8 * hits + min 12 contextSymbols.size) - penalty
    if let some weakest := cutoff then
      if !better (best, name) weakest then failure
    let contexts := overlap contextSymbols (features type)
    let weight := (8 * hits + min 12 contexts : Nat)
    return (Int.ofNat weight - penalty, name)

-- Generic Name JSON uses pretty printing, which cannot round-trip arbitrary
-- components (numeric and hygienic names do occur among type symbols).
private def encodeName (n : Name) : Json :=
  .arr (go n #[]).reverse
where
  go : Name → Array Json → Array Json
    | .anonymous, acc => acc
    | .str p s, acc => go p (acc.push (.str s))
    | .num p k, acc => go p (acc.push (toJson k))

private def decodeName (j : Json) : Except String Name := do
  (← j.getArr?).foldlM (init := .anonymous) fun n p =>
    match p with
    | .str s => .ok (.str n s)
    | other => return .num n (← fromJson? other)

private def encodeBuckets (buckets : Array (Name × Array Name)) : Json :=
  .arr (buckets.map fun (sym, names) => .arr #[encodeName sym, .arr (names.map encodeName)])

private def decodeBuckets (payload : Json) : Except String (Array (Name × Array Name)) := do
  (← payload.getArr?).mapM fun bucket => do
    let fields ← bucket.getArr?
    match fields with
    | #[sym, names] => return (← decodeName sym, ← (← names.getArr?).mapM decodeName)
    | _ => throw "expected a symbol and posting list"

private def schema : String := "zr-postings-v2"

private def indexStamp (env : Environment) : String :=
  s!"{schema}:{Lean.versionString}:{hash env.header.moduleNames}"

private def shard (dir : System.FilePath) (h : UInt64) : System.FilePath :=
  dir / (toString h ++ ".json")

/-- Build postings from declaration types in a clean import environment.
    A hash collision shares a file but not a posting list. -/
elab "#zr_build_index " path:str : command => do
  let env ← getEnv
  let dir : System.FilePath := path.getString
  IO.FS.createDirAll dir
  if !(← dir.readDir).isEmpty then
    throwError "zr-index builder requires an empty directory"
  let mut postings : Std.HashMap Name (Array Name) := {}
  let mut eligibleCount : Nat := 0
  let mut edges : Nat := 0
  for (name, info) in env.constants do
    if let .thmInfo thm := info then
      if eligible env name then
        eligibleCount := eligibleCount + 1
        for sym in features (resultType thm.type) do
          postings := postings.alter sym (fun old => some ((old.getD #[]).push name))
          edges := edges + 1
  let mut shards : Std.HashMap UInt64 (Array (Name × Array Name)) := {}
  for (sym, names) in postings.toArray do
    shards := shards.alter (hash sym) (fun old => some ((old.getD #[]).push (sym, names)))
  for (h, buckets) in shards.toArray do
    let encoded := encodeBuckets buckets
    match decodeBuckets encoded with
    | .ok decoded =>
      if decoded != buckets then
        throwError "zr-index could not round-trip a Lean declaration name"
    | .error err => throwError "zr-index could not encode shard: {err}"
    IO.FS.writeFile (shard dir h) encoded.compress
  -- Written last so partial index builds cannot be queried as complete.
  IO.FS.writeFile (dir / "stamp") (indexStamp env)
  logInfo m!"zr-index theorems={eligibleCount} symbols={postings.size} postings={edges}"

private def readPostings (dir : System.FilePath) (sym : Name) : TacticM (Array Name) := do
  let file := shard dir (hash sym)
  if !(← file.pathExists) then return #[]
  let payload ← IO.FS.readFile file
  match (Json.parse payload >>= decodeBuckets) with
  | .error err => throwError "zr-index could not decode shard: {err}"
  | .ok buckets => return (buckets.find? (fun p => p.1 == sym)).map Prod.snd |>.getD #[]

private def deadlineReached (deadline : Option Nat) : TacticM Bool := do
  if let some limit := deadline then
    return (← IO.getNumHeartbeats) >= limit
  return false

private def rankAccessiblePremisesRaw (indexed : Bool) (atRoot : Bool)
    (deadline : Option Nat := none) (limit : Nat := 5) (bounded : Bool := false) : TacticM (Option (Array Name)) := do
  let start ← IO.getNumHeartbeats
  let time ← IO.monoNanosNow
  if atRoot then evalTactic (← `(tactic| intros))
  let goal ← getMainGoal
  let ranked : Option (Array Name) ← goal.withContext (n := TacticM) do
    let target ← instantiateMVars (← goal.getType)
    let targetSymbols := features target
    let mut contextSymbols : Array Name := #[]
    for fvar in (← getLCtx).getFVarIds do
      let syms := features (← instantiateMVars (← fvar.getType))
      for s in syms do
        if !contextSymbols.contains s then contextSymbols := contextSymbols.push s
    let env ← getEnv
    let mut ranked : Array (Int × Name) := #[]
    if indexed then
      let some path ← IO.getEnv "ZETA_PREMISE_INDEX" |
        throwError "zr-index: missing ZETA_PREMISE_INDEX"
      let dir : System.FilePath := path
      if (← IO.FS.readFile (dir / "stamp")) != indexStamp env then
        throwError "zr-index: import or toolchain mismatch"
      let mut seen : Std.HashSet Name := {}
      let mut visits : Nat := 0
      for sym in targetSymbols do
        if ← deadlineReached deadline then return none
        let posting ← readPostings dir sym
        if ← deadlineReached deadline then return none
        for name in posting do
          if deadline.isSome then
            visits := visits + 1
            if visits % 64 == 0 then
              if ← deadlineReached deadline then return none
          if seen.contains name then continue
          seen := seen.insert name
          if eligible env name then
            if let some (.thmInfo thm) := env.find? name then
              let cutoff := if bounded && ranked.size >= limit then ranked.back? else none
              if let some pair := score targetSymbols contextSymbols name thm.type cutoff then
                ranked := if bounded then pushBest ranked limit pair else ranked.push pair
    else
      for (name, info) in env.constants do
        if let .thmInfo thm := info then
          if eligible env name then
            if let some pair := score targetSymbols contextSymbols name thm.type then
              ranked := ranked.push pair
    if ← deadlineReached deadline then return none
    let finished := if bounded && indexed then ranked.map Prod.snd else finishRank ranked limit
    if ← deadlineReached deadline then return none
    return some finished
  let some names := ranked | return none
  let consumed := (← IO.getNumHeartbeats) - start
  let ns := (← IO.monoNanosNow) - time
  if atRoot then
    logInfo m!"zr-retrieval top={(names.toList.map Name.toString)}"
    logInfo m!"zr-rank raw_heartbeats={consumed} elapsed_ns={ns}"
  return some names

private def rankAccessiblePremises (indexed : Bool) : TacticM (Array Name) := do
  return (← rankAccessiblePremisesRaw indexed true).getD #[]

private def searchRetrievedPremise (indexed : Bool) : TacticM Unit := do
  let candidates ← rankAccessiblePremises indexed
  let some top := candidates[0]? | throwError "zr-retrieval: no matching accessible theorem"
  let name := mkIdent top
  evalTactic (← `(tactic| zr_search $name))

/-- Rank accessible theorem declarations by symbols in their types. -/
elab "zr_retrieved_search" : tactic => searchRetrievedPremise false

/-- Identical scoring over candidates from precomputed symbol postings. -/
elab "zr_indexed_search" : tactic => searchRetrievedPremise true

/-- Stop the optional lookup cooperatively. Do not change Lean's global
    heartbeat context: a local deadline is a normal miss, not a tactic error. -/
private def retrieveLate (rootHint : Name) : TacticM (String × Option Name) := do
  let start ← IO.getNumHeartbeats
  let ctx ← readThe Core.Context
  let remaining := if ctx.maxHeartbeats == 0 then 75_000_000
                   else ctx.maxHeartbeats - (start - ctx.initHeartbeats)
  let allowance := min 55_000_000 (remaining - 20_000_000)
  if allowance < 5_000_000 then return ("reserve", none)
  let names ← rankAccessiblePremisesRaw true false (some (start + allowance))
  Core.checkMaxHeartbeats "zr-late"
  let some names := names | return ("lookup_cap", none)
  let some next := names.find? (· != rootHint) | return ("no_new_premise", none)
  return ("ranked", some next)

elab "zr_indexed_residual" : tactic => do
  let some top := (← rankAccessiblePremises true)[0]? |
    throwError "zr-retrieval: no matching accessible theorem"
  runPremiseSearch #[mkIdent top] false (some (retrieveLate top))

private def searchShortlist (rerank : Bool) : TacticM Unit := do
  let names := (← rankAccessiblePremises true).take 3
  if names.isEmpty then throwError "zr-retrieval: no matching accessible theorem"
  runPremiseSearch (names.map mkIdent) rerank

/-- Fixed width-two control for measuring the cost of delaying a lookup. -/
elab "zr_indexed_top_two" : tactic => do
  let names := (← rankAccessiblePremises true).take 2
  if names.isEmpty then throwError "zr-retrieval: no matching accessible theorem"
  runPremiseSearch (names.map mkIdent)

elab "zr_indexed_top_three" : tactic => searchShortlist false
elab "zr_indexed_probe_three" : tactic => searchShortlist true

/-- Controlled shortlist experiment. Positive widths all pay for the same
    ranking pass; zero uses the same search without retrieval. -/
elab "zr_width_search " width:num : tactic => do
  let n := width.getNat
  unless (#[0, 1, 3, 6] : Array Nat).contains n do
    throwError "zr-width: expected 0, 1, 3, or 6"
  if n == 0 then
    evalTactic (← `(tactic| intros))
    runPremiseSearch #[]
  else
    let names := (← rankAccessiblePremisesRaw true true none 6).getD #[]
    runPremiseSearch ((names.take n).map mkIdent)

elab "zr_bounded_width_six" : tactic => do
  let names := (← rankAccessiblePremisesRaw true true none 6 true).getD #[]
  runPremiseSearch (names.map mkIdent)

elab "zr_index_rank_six" : tactic =>
  discard (rankAccessiblePremisesRaw true true none 6)

elab "zr_bounded_rank_six" : tactic =>
  discard (rankAccessiblePremisesRaw true true none 6 true)

-- These probes report rankings without running proof search or accepting a proof.
elab "zr_rank_report" : tactic => discard (rankAccessiblePremises false)
elab "zr_index_rank_report" : tactic => discard (rankAccessiblePremises true)

/-- A failed or budget-limited exact search must not starve retrieval.
    Work already spent still counts against the enclosing tactic budget. -/
private def tryNativeExact (allowance : Nat) : TacticM Bool := do
  let saved ← Tactic.saveState
  let start ← IO.getNumHeartbeats
  let ctx ← readThe Core.Context
  let used := start - ctx.initHeartbeats
  let available := if ctx.maxHeartbeats == 0 then allowance else ctx.maxHeartbeats - used
  let localLimit := min allowance available
  if localLimit == 0 then return false
  let done ← (do
    withTheReader Core.Context (fun c => {c with initHeartbeats := start, maxHeartbeats := localLimit}) do
      withoutRecover <| evalTactic (← `(tactic| (exact?; done)))
      Core.checkMaxHeartbeats "zr-native-exact"
    pure true) <|> pure false
  if !done then saved.restore true
  Core.checkMaxHeartbeats "zr-portfolio"
  let spent := (← IO.getNumHeartbeats) - start
  logInfo m!"zr-native solved={done} spent={spent} local_limit={localLimit}"
  return done

private def boundedOne : TacticM Unit := do
  let names := (← rankAccessiblePremisesRaw true true none 6 true).getD #[]
  runPremiseSearch ((names.take 1).map mkIdent)

elab "zr_bounded_one" : tactic => boundedOne

elab "zr_portfolio" : tactic => do
  evalTactic (← `(tactic| intros))
  if ← tryNativeExact 50_000_000 then
    logInfo "zr-portfolio solved_by=native"
  else
    boundedOne
    logInfo "zr-portfolio solved_by=retrieval"

-- A recovery fixture checks that a missed exact search returns a live goal.
elab "zr_test_native_miss" : tactic => do
  if ← tryNativeExact 1000 then throwError "unexpected proof in recovery fixture"

end ZetaReplay

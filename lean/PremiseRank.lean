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

private def finishRank (ranked : Array (Int × Name)) : Array Name :=
  ((ranked.qsort fun (s, a) (t, b) =>
    s > t || (s == t && a.toString < b.toString)).take 5).map Prod.snd

private def score (targetSymbols contextSymbols : Array Name)
    (name : Name) (type : Expr) : Option (Int × Name) := do
  let result := features (resultType type)
  let hits := overlap targetSymbols result
  if hits == 0 then none else
    let contexts := overlap contextSymbols (features type)
    let weight := (8 * hits + min 12 contexts : Nat)
    return (Int.ofNat weight - Int.ofNat (result.size - hits), name)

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

private def rankAccessiblePremises (indexed : Bool) : TacticM (Array Name) := do
  let start ← IO.getNumHeartbeats
  let time ← IO.monoNanosNow
  evalTactic (← `(tactic| intros))
  let goal ← getMainGoal
  let ranked ← goal.withContext do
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
      for sym in targetSymbols do
        for name in (← readPostings dir sym) do
          if seen.contains name then continue
          seen := seen.insert name
          if eligible env name then
            if let some (.thmInfo thm) := env.find? name then
              if let some pair := score targetSymbols contextSymbols name thm.type then
                ranked := ranked.push pair
    else
      for (name, info) in env.constants do
        if let .thmInfo thm := info then
          if eligible env name then
            if let some pair := score targetSymbols contextSymbols name thm.type then
              ranked := ranked.push pair
    return finishRank ranked
  let consumed := (← IO.getNumHeartbeats) - start
  let ns := (← IO.monoNanosNow) - time
  logInfo m!"zr-retrieval top={(ranked.toList.map Name.toString)}"
  logInfo m!"zr-rank raw_heartbeats={consumed} elapsed_ns={ns}"
  return ranked

private def searchRetrievedPremise (indexed : Bool) : TacticM Unit := do
  let candidates ← rankAccessiblePremises indexed
  let some top := candidates[0]? | throwError "zr-retrieval: no matching accessible theorem"
  let name := mkIdent top
  evalTactic (← `(tactic| zr_search $name))

/-- Rank accessible theorem declarations by symbols in their types. -/
elab "zr_retrieved_search" : tactic => searchRetrievedPremise false

/-- Identical scoring over candidates from precomputed symbol postings. -/
elab "zr_indexed_search" : tactic => searchRetrievedPremise true

private def searchShortlist (rerank : Bool) : TacticM Unit := do
  let names := (← rankAccessiblePremises true).take 3
  if names.isEmpty then throwError "zr-retrieval: no matching accessible theorem"
  runPremiseSearch (names.map mkIdent) rerank

elab "zr_indexed_top_three" : tactic => searchShortlist false
elab "zr_indexed_probe_three" : tactic => searchShortlist true

-- These probes report rankings without running proof search or accepting a proof.
elab "zr_rank_report" : tactic => discard (rankAccessiblePremises false)
elab "zr_index_rank_report" : tactic => discard (rankAccessiblePremises true)

end ZetaReplay

import Lean.Replay
import Lean.Util.Path
/-! Re-run Lean's kernel on the entire local development. The base
environment for replay contains only external package imports. -/
open Lean

private def localModule (m : Name) : Bool :=
  (`LinearTest).isPrefixOf m || (`Recovery).isPrefixOf m || (`Advance).isPrefixOf m ||
    #[`LinearTest,
    `UniformProof,
    `AddressDigits,
    `AddressDigitsCode,
    `AddressDigitsSupport,
    `AddressDigitsTape,
    `AddressGroup,
    `AddressGroupSize,
    `AddressRuntime,
    `AddressSize,
    `BitCost,
    `BlockGame,
    `BlockNames,
    `BlockShape,
    `Bound,
    `Branches,
    `Carry,
    `CarryDigits,
    `CarryHonest,
    `CarryProbe,
    `CarryRun,
    `CarryTape,
    `CarryThreshold,
    `CarryWire,
    `ChartExtraction,
    `Completeness,
    `Complexity,
    `Convert,
    `ConvertAlphabet,
    `ConvertBlock,
    `ConvertBudget,
    `ConvertMachine,
    `ConvertModels,
    `ConvertRun,
    `Coupling,
    `DeckCells,
    `DeckDecode,
    `DeckRun,
    `DeckWork,
    `Descriptor,
    `Driver,
    `DriverScan,
    `DummyAccess,
    `DummyAddress,
    `DummyAddressBound,
    `DummyAddressGuard,
    `DummyBlock,
    `DummyColors,
    `DummyConstants,
    `DummyCut,
    `DummyExternal,
    `DummyFamily,
    `DummyFixed,
    `DummyGeometry,
    `DummyGuard,
    `DummyHalt,
    `DummyHaltCore,
    `DummyJoint,
    `DummyMiss,
    `DummyMix,
    `DummyNative,
    `DummyOccurrence,
    `DummyOrdinary,
    `DummyPaint,
    `DummyPoints,
    `DummyPosition,
    `DummyPositionBound,
    `DummyProfile,
    `DummyRank,
    `DummyReadout,
    `DummyRestore,
    `DummyStructure,
    `DummyTransfer,
    `DummyWalk,
    `Effective,
    `EffectiveClass,
    `ExplicitCoins,
    `ExplicitMarginal,
    `ExprCost,
    `Extension,
    `Finite,
    `FiniteGame,
    `GroupEnumerate,
    `Implementation,
    `Incidence,
    `IndexedAssemble,
    `IndexedConvert,
    `IndexedCost,
    `IndexedDeck,
    `IndexedDirect,
    `IndexedFrame,
    `IndexedGeometry,
    `IndexedHonest,
    `IndexedLift,
    `IndexedPrice,
    `IndexedRealization,
    `IndexedSignal,
    `IndexedSource,
    `IndexedSupport,
    `IndexedTables,
    `IndexedTagged,
    `IndexedTape,
    `InputAddress,
    `InputBinding,
    `InputBlock,
    `InputBridge,
    `InputBudget,
    `InputCarry,
    `InputComputation,
    `InputDeck,
    `InputDecode,
    `InputExperiment,
    `InputLanguage,
    `InputMarginal,
    `InputMixture,
    `InputOccurrences,
    `InputPlan,
    `InputPredicate,
    `InputQuery,
    `InputRecovery,
    `InputTables,
    `InputTransducer,
    `InputWork,
    `InputWrite,
    `Labels,
    `Local,
    `LocalSpec,
    `Lookup,
    `LotteryWork,
    `MaskBlueprint,
    `MaskCompute,
    `MaskRuntime,
    `Masked,
    `MessageAddress,
    `MessageCode,
    `MessageField,
    `MessagePolynomial,
    `Mix,
    `MixedTape,
    `Names,
    `OnNames,
    `OneRound,
    `Operators,
    `OriginChecks,
    `OriginConcrete,
    `OriginLift,
    `OriginModel,
    `Padding,
    `PerTape,
    `Physical,
    `Pick,
    `PlaceRuntime,
    `Plans,
    `PrimeCode,
    `ProgramClock,
    `ProgramRuntime,
    `Projective,
    `Protocol,
    `PublicNames,
    `PublicProgram,
    `QuantumGap,
    `RawSupport,
    `Recovered,
    `Reduction,
    `Reference,
    `Rename,
    `Resample,
    `ResampleGame,
    `ResampleList,
    `ResampleTime,
    `Resources,
    `RowData,
    `Run,
    `Sampling,
    `ScanCost,
    `ScanDigits,
    `ScanEffective,
    `ScanGame,
    `ScanProgram,
    `ScanPublic,
    `Sequential,
    `SharePorts,
    `SharpGames,
    `SharpTransfer,
    `Simulation,
    `SimulatorScan,
    `SlotSize,
    `Soundness,
    `SparseFrame,
    `SparseMatch,
    `SparseOp,
    `SparseOpDeck,
    `SparseOpGap,
    `SparseOpGenerator,
    `SparseOpList,
    `SparseOpReplace,
    `SparseOpTests,
    `SparsePhase,
    `Statement,
    `StrategyExtension,
    `StreamClass,
    `TapeBound,
    `TapeOnly,
    `TapeRecord,
    `TapeRecordModels,
    `TapeRecords,
    `TapeRecordsCost,
    `TapeRecordsEquality,
    `TapeRecordsPublic,
    `TapeRecordsRun,
    `TestCode,
    `TestCompiler,
    `TestCost,
    `TestMix,
    `TestResample,
    `TestRun,
    `Theorem10_1,
    `Trim,
    `TupleGates,
    `TupleRates,
    `TupleRead,
    `TupleRun,
    `TupleShared,
    `TupleTables,
    `TupleTape,
    `TupleViews,
    `TypedSource,
    `Uniform,
    `Universal,
    `WordBridge,
    `WordRecovery,
    `PZK].contains m

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let mut todo := [(`PZK,false)]
  let mut order : Array Name := #[]
  let mut byMod : NameMap (Array ConstantInfo) := {}
  let mut seen : NameSet := {}
  let mut imports : NameSet := {}
  let mut omitted : NameSet := {}
  let mut localCount := 0
  let mut cs : Std.HashMap Name ConstantInfo := {}
  repeat
    match todo with
    | [] => break
    | (m,post) :: ms =>
      todo := ms
      if post then
        order := order.push m
        continue
      if seen.contains m then continue
      seen := seen.insert m
      let (data, _) ← readModuleData (← findOLean m)
      localCount := localCount + 1
      byMod := byMod.insert m data.constants
      todo := (m,true) :: todo
      for i in data.imports do
        if localModule i.module then todo := (i.module,false) :: todo else imports := imports.insert i.module
      for c in data.constants do
        if c.isUnsafe || c.isPartial then
          omitted := omitted.insert c.name
          continue
        if c matches .axiomInfo _ then throw <| IO.userError s!"Unproved constant {c.name}"
        cs := cs.insert c.name c
  unless localCount == 1416 do throw <| IO.userError "Incomplete module coverage"
  for (_,ci) in cs do
    for k in ci.getUsedConstantsAsSet do
      if omitted.contains k then throw <| IO.userError s!"Reference from {ci.name} to {k}"
  IO.println s!"Excluded {omitted.toList.length} unsafe or partial implementations. No logical declaration depends on them."
  let base ← importModules (imports.toList.toArray.map fun n => {module := n}) {} 0
  for m in base.header.moduleNames do
    if localModule m then throw <| IO.userError s!"Unexpected local import {m}"
  for (n,_) in cs do
    if (base.toKernelEnv.find? n).isSome then throw <| IO.userError s!"Preexisting declaration {n}"
  IO.println s!"Base contains {base.header.moduleNames.size} external modules and no local modules."
  IO.println s!"Replaying {cs.size} declarations from {localCount} local modules."
  (← IO.getStdout).flush
  let mut out := base
  let mut checked := 0
  let mut steps := 0
  for m in order do
    let some infos := byMod.find? m | throw <| IO.userError s!"Missing module {m}"
    let mut block : Std.HashMap Name ConstantInfo := {}
    for c in infos do
      if c.isUnsafe || c.isPartial then continue
      if let some old := out.toKernelEnv.find? c.name then
        match old,c with
        | .thmInfo a,.thmInfo b =>
          unless a.levelParams == b.levelParams && Expr.equal a.type b.type && Expr.equal a.value b.value do
            throw <| IO.userError s!"Mismatched theorem {c.name}"
        | _,_ => throw <| IO.userError s!"Duplicate {c.name}"
      else block := block.insert c.name c
    -- Keep the exact persistent kernel environment. Reset only the
    -- per-module elaborator cache, which erases private name prefixes.
    out ← Environment.replay block (Environment.ofKernelEnv out.toKernelEnv)
    checked := checked + block.size
    steps := steps + 1
    if steps % 100 == 0 then
      IO.println s!"Replayed {steps} modules and {checked} declarations."
      (← IO.getStdout).flush
  unless checked == cs.size && steps == localCount do throw <| IO.userError "Count mismatch"
  for (n,_) in cs do
    if (out.toKernelEnv.find? n).isNone then throw <| IO.userError s!"Missing after replay {n}"
  for n in [`PZK.Compiled.theorem_10_1,
      `PZK.Compiled.sharp_lower,
      `PZK.Compiled.upper,
      `PZK.Compiled.every_model,
      `PZK.Compiled.Program.uniform,
      `PZK.Compiled.Program.interface,
      `PZK.Compiled.Program.clocked,
      `PZK.Compiled.Program.comparison_le,
      `PZK.Compiled.Program.everyTape,
      `PZK.Compiled.Program.oneRound,
      `PZK.Compiled.Program.Round.law,
      `PZK.Compiled.all_codes,
      `PZK.Input.Index.Dummy.quantum_gap,
      `PZK.Input.Index.Dummy.of_readout,
      `PZK.Input.Index.Dummy.soundness,
      `PZK.Input.Index.Parameters.total,
      `PZK.Input.Index.Parameters.exists_params,
      `PZK.Input.Index.Parameters.gap,
      `PZK.Input.Index.Parameters.threshold_all,
      `PZK.SparseOp.Deck.read_matrices,
      `PZK.Input.Index.binary_arithmetic,
      `PZK.Input.Index.MaskRuntime.run_eq,
      `PZK.Input.Index.Budget.deckRun_le,
      `PZK.TestResample.sequence,
      `PZK.TapeRecord.Public.exact,
      `PZK.TapeRecord.total_poly,
      `LinearTest.Language.theorem_1_1,
      `PZK.Stream.linear_equality,
      `PZK.Stream.sampler,
      `PZK.Stream.program_bounds,
      `PZK.Stream.promote,
      `PZK.Stream.simulation,
      `PZK.Input.GameConstruction.conclusion,
      `PZK.Input.Experiment.characterization,
      `PZK.Input.Index.roundtrip,
      `PZK.Input.Transducer.language_linear,
      `PZK.Input.Work.query_spec,
      `PZK.Input.Tables.sound,
      `PZK.Input.binding,
      `PZK.Input.enumerable,
      `PZK.Message.distance,
      `PZK.Message.primeDistance,
      `PZK.AddressGroup.lemma_2_11,
      `PZK.Carry.from_probes,
      `PZK.ResampleGame.lemma_9_3,
      `PZK.ResampleGame.run_cost,
      `PZK.SparseOp.lemma_6_5,
      `PZK.SparseOp.Deck.extraction,
      `PZK.IndexedTape.Plan.fair_bounded,
      `PZK.theorem_10_1_of_short_tape,
      `PZK.public_result,
      `PZK.on_names,
      `PZK.ShortTape.output,
      `PZK.effective_upper,
      `PZK.Theorem10_1.intermediate,
      `PZK.finite_game,
      `PZK.active_game,
      `PZK.resampled_game,
      `PZK.lemma_10_5,
      `PZK.Blocks.recover_strategy,
      `PZK.Blocks.loss_bound,
      `PZK.upper,
      `PZK.theorem_10_1_of_sparse_lower,
      `PZK.Universal.of_tests,
      `PZK.physical_simulation,
      `PZK.Binary.indexed_time,
      `PZK.Binary.Program.ask_correct,
      `PZK.Binary.Program.grade_correct,
      `PZK.Binary.Program.simulate_correct] do
    unless cs.contains n do throw <| IO.userError s!"Missing target {n}"
  IO.println "PASS Lean.Environment.replay"

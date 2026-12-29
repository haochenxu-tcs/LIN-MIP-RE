import PZK
import Lean.Util.CollectAxioms
open Lean

#check PZK.Compiled.theorem_10_1
#print PZK.Compiled.Theorem10_1
#print PZK.Compiled.PZKLog
#print PZK.Compiled.RegisterClass
#print PZK.Compiled.Precise
#print PZK.Compiled.Program.Wins
#print PZK.Compiled.Program.EveryTape
#check PZK.Compiled.Program.oneRound
#check PZK.Compiled.sharp_lower
#check PZK.Compiled.every_model
#check PZK.Input.Index.Dummy.quantum_gap
#check PZK.Compiled.all_codes
#check PZK.Stream.linear_equality
#check PZK.effective_upper
#check PZK.upper
#check PZK.finite_game
#print PZK.Output
#check PZK.physical_simulation
#print axioms PZK.Compiled.theorem_10_1
#print axioms PZK.Compiled.sharp_lower
#print axioms PZK.Compiled.upper
#print axioms PZK.Compiled.every_model
#print axioms PZK.Compiled.Program.uniform
#print axioms PZK.Compiled.Program.interface
#print axioms PZK.Compiled.Program.clocked
#print axioms PZK.Compiled.Program.comparison_le
#print axioms PZK.Compiled.Program.everyTape
#print axioms PZK.Compiled.Program.oneRound
#print axioms PZK.Compiled.Program.Round.law
#print axioms PZK.Compiled.all_codes
#print axioms PZK.Input.Index.Dummy.quantum_gap
#print axioms PZK.Input.Index.Dummy.of_readout
#print axioms PZK.Input.Index.Dummy.soundness
#print axioms PZK.Input.Index.Parameters.total
#print axioms PZK.Input.Index.Parameters.exists_params
#print axioms PZK.Input.Index.Parameters.gap
#print axioms PZK.Input.Index.Parameters.threshold_all
#print axioms PZK.SparseOp.Deck.read_matrices
#print axioms PZK.Input.Index.binary_arithmetic
#print axioms PZK.Input.Index.MaskRuntime.run_eq
#print axioms PZK.Input.Index.Budget.deckRun_le
#print axioms PZK.TestResample.sequence
#print axioms PZK.TapeRecord.Public.exact
#print axioms PZK.TapeRecord.total_poly
#print axioms LinearTest.Language.theorem_1_1
#print axioms PZK.Stream.linear_equality
#print axioms PZK.Stream.sampler
#print axioms PZK.Stream.program_bounds
#print axioms PZK.Stream.promote
#print axioms PZK.Stream.simulation
#print axioms PZK.Input.GameConstruction.conclusion
#print axioms PZK.Input.Experiment.characterization
#print axioms PZK.Input.Index.roundtrip
#print axioms PZK.Input.Transducer.language_linear
#print axioms PZK.Input.Work.query_spec
#print axioms PZK.Input.Tables.sound
#print axioms PZK.Input.binding
#print axioms PZK.Input.enumerable
#print axioms PZK.Message.distance
#print axioms PZK.Message.primeDistance
#print axioms PZK.AddressGroup.lemma_2_11
#print axioms PZK.Carry.from_probes
#print axioms PZK.ResampleGame.lemma_9_3
#print axioms PZK.ResampleGame.run_cost
#print axioms PZK.SparseOp.lemma_6_5
#print axioms PZK.SparseOp.Deck.extraction
#print axioms PZK.IndexedTape.Plan.fair_bounded
#print axioms PZK.theorem_10_1_of_short_tape
#print axioms PZK.public_result
#print axioms PZK.on_names
#print axioms PZK.ShortTape.output
#print axioms PZK.effective_upper
#print axioms PZK.Theorem10_1.intermediate
#print axioms PZK.finite_game
#print axioms PZK.active_game
#print axioms PZK.resampled_game
#print axioms PZK.lemma_10_5
#print axioms PZK.Blocks.recover_strategy
#print axioms PZK.Blocks.loss_bound
#print axioms PZK.upper
#print axioms PZK.theorem_10_1_of_sparse_lower
#print axioms PZK.Universal.of_tests
#print axioms PZK.physical_simulation
#print axioms PZK.Binary.indexed_time
#print axioms PZK.Binary.Program.ask_correct
#print axioms PZK.Binary.Program.grade_correct
#print axioms PZK.Binary.Program.simulate_correct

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

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut roots : Array Name := #[]
  let mut mods := 0
  let mut seen : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if localModule mod then
      mods := mods + 1
      for c in data.constants do
        if c.isUnsafe || c.isPartial then continue
        if let ConstantInfo.axiomInfo _ := c then throwError "unproved constant {c.name}"
        if seen.contains c.name then continue
        seen := seen.insert c.name
        roots := roots.push c.name
  unless mods == 1416 do throwError "Incomplete module coverage {mods}"
  let (_, st) := ((roots.forM CollectAxioms.collect).run env).run {}
  for a in st.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "unexpected dependency {a}"
  IO.println s!"PASS modules={mods} project constants={roots.size} transitive axioms={st.axioms}"

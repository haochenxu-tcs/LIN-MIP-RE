import StackComplete
import Lean.Util.CollectAxioms
open Lean

#print PZK.Theorem10_1
#print LIN91.Theorem9_1
#print PZK.Precise
#print LIN91.Precise
#print PZK.CountAccess.Access
#print LinearTest.PolyStack.Computes
#print Fast.Theorem9_1
#print Fast.Theorem10_1
#print Fast.Details
#print Fast.Checked
#print Fast.Clocks
#print Fast.Runs
#print LIN91.Costs
#print Fast.ExactWin
#print Fast.Replies
#print Fast.StackTarget
#check Strict.complete
#print axioms Strict.complete
#check Strict.simultaneous
#print axioms Strict.simultaneous
#check PZK.theorem_10_1
#print axioms PZK.theorem_10_1
#check LIN91.theorem_9_1
#print axioms LIN91.theorem_9_1
#check Fast.stackTarget
#print axioms Fast.stackTarget
#check Strict.shortTape
#print axioms Strict.shortTape
#check Strict.uniform
#print axioms Strict.uniform
#check Strict.access
#print axioms Strict.access
#check Strict.programAccess
#print axioms Strict.programAccess
#check Strict.machines
#print axioms Strict.machines
#check Strict.Native.fields
#print axioms Strict.Native.fields
#check Strict.nativeAccess
#print axioms Strict.nativeAccess
#check Strict.DeckPT.deck
#print axioms Strict.DeckPT.deck
#check Strict.PT.mask
#print axioms Strict.PT.mask
#check Strict.PT.whole
#print axioms Strict.PT.whole
#check Strict.PT.program
#print axioms Strict.PT.program
#check Strict.PT.length
#print axioms Strict.PT.length
#check Strict.PT.prefix
#print axioms Strict.PT.prefix
#check Strict.PT.greatest
#print axioms Strict.PT.greatest
#check Strict.PT.sumRange
#print axioms Strict.PT.sumRange
#check Strict.Engine.Ready.ptSameRow
#print axioms Strict.Engine.Ready.ptSameRow
#check Strict.Engine.Ready.ptSamePort
#print axioms Strict.Engine.Ready.ptSamePort
#check Bridge.W.realize
#print axioms Bridge.W.realize
#check Bridge.stack
#print axioms Bridge.stack
#check Bridge.Driver.produce
#print axioms Bridge.Driver.produce
#check Bridge.Driver.prepare
#print axioms Bridge.Driver.prepare
#check Bridge.W.columns
#print axioms Bridge.W.columns
#check Bridge.W.resample
#print axioms Bridge.W.resample
#check Bridge.N.div
#print axioms Bridge.N.div
#check Bridge.N.mul
#print axioms Bridge.N.mul
#check Bridge.N.pow
#print axioms Bridge.N.pow
#check Bridge.Realizes.readPrefix
#print axioms Bridge.Realizes.readPrefix
#check Fast.theorem_9_1
#print axioms Fast.theorem_9_1
#check Fast.theorem_10_1
#print axioms Fast.theorem_10_1
#check Fast.simultaneous
#print axioms Fast.simultaneous
#check Fast.intermediate
#print axioms Fast.intermediate
#check Fast.class_certificates
#print axioms Fast.class_certificates
#check Fast.everyClock
#print axioms Fast.everyClock
#check Fast.rowCorrect
#print axioms Fast.rowCorrect
#check Fast.sourceAccess
#print axioms Fast.sourceAccess
#check Fast.publicAccess
#print axioms Fast.publicAccess
#check Fast.nativeAccess
#print axioms Fast.nativeAccess
#check Fast.PT.whole
#print axioms Fast.PT.whole
#check Fast.PT.mask
#print axioms Fast.PT.mask
#check Fast.DeckPT.deck
#print axioms Fast.DeckPT.deck
#check Fast.PT.determined
#print axioms Fast.PT.determined
#check Fast.Meter.Billed.capped
#print axioms Fast.Meter.Billed.capped
#check Fast.PT.runs
#print axioms Fast.PT.runs
#check Fast.Runs.determined
#print axioms Fast.Runs.determined
#check Fast.runs_iff
#print axioms Fast.runs_iff
#check Fast.short_source
#print axioms Fast.short_source
#check Fast.stack_only
#print axioms Fast.stack_only
#check PZK.CountAccess.typed_uniform_iff
#print axioms PZK.CountAccess.typed_uniform_iff
#check LIN91.costs
#print axioms LIN91.costs
#check LIN91.Mixed.theorem_9_1
#print axioms LIN91.Mixed.theorem_9_1
#check LIN91.theorem_9_1_of_10_1
#print axioms LIN91.theorem_9_1_of_10_1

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
    `PZK,
    `PTCore,
    `PTTime,
    `PTInputs,
    `PTArith,
    `PTResidue,
    `PTAddress,
    `PTView,
    `PTDeck,
    `PTMask,
    `PTMix,
    `PTConvert,
    `PTRaw,
    `LastSyntax,
    `LastMile,
    `PTLast,
    `PTPublic,
    `PTClock,
    `Theorem9_1,
    `Quantitative,
    `Complete,
    `CountAccess,
    `StackBridge,
    `Words,
    `Backend,
    `Routine,
    `Stacks,
    `Registers,
    `ScanCode,
    `Realize,
    `ArithmeticBits,
    `ArithmeticScan,
    `ArithmeticBase,
    `ArithmeticIter,
    `Arithmetic,
    `Packing,
    `Lists,
    `ListTables,
    `ListOps,
    `Columns,
    `ListArith,
    `ListSample,
    `PhysicalInputs,
    `PhysicalDriver,
    `PhysicalPrefix,
    `PhysicalBank,
    `StackMachineCompiler,
    `StrictCore,
    `StrictLoop,
    `StrictBound,
    `StrictInput,
    `StrictArith,
    `StrictResidue,
    `StrictAddress,
    `StrictMask,
    `StrictMix,
    `StrictDeck,
    `StrictTables,
    `StrictConvert,
    `StrictRaw,
    `StrictLast,
    `StrictPublic,
    `StrictAccess,
    `StrictMachines,
    `StackComplete].contains m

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
  unless mods == 1480 do throwError "Incomplete module coverage {mods}"
  let (_, st) := ((roots.forM CollectAxioms.collect).run env).run {}
  for a in st.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "unexpected dependency {a}"
  IO.println s!"PASS modules={mods} project constants={roots.size} transitive axioms={st.axioms}"

# Theorem 10.1 of LIN-Optimal-PZK

The main declaration is in [Theorem10_1.lean](Theorem10_1.lean). It has no hypotheses.

```lean
import Theorem10_1

#check PZK.Compiled.theorem_10_1
#print PZK.Compiled.Theorem10_1
#print axioms PZK.Compiled.theorem_10_1
```

Lean expands the target to

```lean
∃ s' : ℝ, 0 < s' ∧ s' < 1 ∧ PZK.Compiled.PZKLog s' = PZK.RE ∧
  ∀ L ∈ PZK.RE, PZK.Compiled.Precise s' L
```

The conclusion includes both the equality in (197) and the more precise assertion after it. The proof of `sharp_lower` first chooses the finite structural parameters, then the gap, then a program for the given language. It has no premise asserting a short sampler, a quantum gap, an arithmetic reduction or a zero-knowledge transformation. [ProofPaths.lean](ProofPaths.lean) checks that the main declaration depends on the corresponding proofs. [audit/paths.txt](audit/paths.txt) lists the paths.

## What the quantifiers mean

* **Languages and constants.** Inputs are finite lists of Booleans. `PZK.RE` uses Mathlib's `REPred`. One real soundness threshold works simultaneously for all languages and lengths. Polynomial and communication constants may depend on the fixed language program.
* **The game.** [LinearTest/Game.lean](LinearTest/Game.lean) defines a row tape, named rows, an ordered list of distinct variables per row and a right-hand side. A joint strategy has arbitrary positive finite local dimensions, a complex density matrix and POVMs. Alice returns a vector of bits indexed by the ports in her row. Bob returns one Boolean. Acceptance requires correct parity and agreement at the sampled port. The entangled value is the supremum of the scores over all such strategies.
* **Perfect completeness and simulation.** In [PublicProgram.lean](PublicProgram.lean), `Program.Wins` requires, for each member, a single strategy of score exactly one. That strategy occurs outside all four quantifiers for the two questions and the two answers. Its Born probabilities agree with one fixed numerical simulator on the whole Cartesian product, including nonincident pairs. The simulator takes the input and public identifiers and uses three independent fair bits. It never receives the strategy or its shared mask. For a nonmember the entire supremum is at most the threshold.
* **Questions and randomness.** `Program.Interface` gives the two injective encodings, their bit bounds and the law of the public messages. [OneRound.lean](OneRound.lean) proves the joint law of the sampled row and retained position on one fair tape, and correctness of grading for every reply. The two final tape bits give a uniform position on a four-variable row and are ignored on a singleton. Eight slot bits precede them. The costs include all ten bits. Different names can carry the same equation.
* **Sharp bounds.** `Precise` requires arity one or four, all rows in the image of the tape, and every variable in a row. Consequently the two list cardinalities count exactly the marginal supports. For every word of length $n\ge 2$, the maximum of both transmitted lengths and the fair tape length is at most $\log_2 n-\log_2\log_2 n+D$. Each support size is at most $K n/\log_2 n$. These pointwise bounds hold for all tapes, hence for the maxima at each length. See [Resources.lean](Resources.lean) and [SharpGames.lean](SharpGames.lean). Correctness and running-time bounds also include the empty word and words of length one.
* **Alphabets.** The two alphabets are the images of the injective identifiers. Unused bit patterns are outside those alphabets. [Padding.lean](Padding.lean) also proves an extension for the convention that fills unused indices with default measurements.

## Uniform computation and scope

The manuscript specifies a polynomial-time classical verifier without prescribing a particular instruction set. This project uses a mixed computation model. The definition of `PZK.Compiled.PZKLog` in [Theorem10_1.lean](Theorem10_1.lean) is a union over the following two forms of implementation.

1. [Protocol.lean](Protocol.lean) and [Statement.lean](Statement.lean) allow general polynomially clocked stack access to the numerical game fields, either directly or with the indexed expression evaluator. A separate clocked classical simulator is allowed. The logarithmic class bounds the questions and does not impose a logarithmic random tape on these verifiers.
2. `RegisterClass` allows the specific finite-table and arithmetic programs constructed here. The program data are a finite partial-recursive code and fixed certified parameters as in [IndexedSource.lean](IndexedSource.lean). The parameters include finite lists of relations. The proofs carried with these lists are used only in the correctness proofs. There is no stream of advice indexed by the input length. The program is fixed before the input. Its methods determine sampling, grading and simulation.

The lower inclusion gives an implementation of the second form for each language. `Program.uniform` checks the interface, one-round protocol, width and clocks. The following details specify how to interpret these clocks.

* [InputTransducer.lean](InputTransducer.lean) uses finite-control stack machines for the two linear input passes. [InputWork.lean](InputWork.lean) defines arithmetic runs with a step count and peak register width. Their charge is the count times the square of one plus the width. [InputQuery.lean](InputQuery.lean) includes the search for the modulus and evaluation of symbol coordinates.
* [DeckRun.lean](DeckRun.lean) and [MaskRuntime.lean](MaskRuntime.lean) implement the two growing parts of the test generator. Fixed finite alphabets, relator data and control tables depend only on program constants. [IndexedCost.lean](IndexedCost.lean) bounds the prepass and the resampling pass. [IndexedConvert.lean](IndexedConvert.lean) pays for conversion to a parity row.
* [TapeRecordsEquality.lean](TapeRecordsEquality.lean) implements comparisons on strings and bounds rewinds. [TapeRecordsCost.lean](TapeRecordsCost.lean) totals the costs of the representative searches. [ProgramClock.lean](ProgramClock.lean) composes the charges. [PerTape.lean](PerTape.lean) bounds the individual verifier and simulator runs by a common polynomial. It charges for a local parity and incidence test, input and output, and at most four scanned simulator ports. The analysis permits recomputation. Upper bounds such as the worst record price are accounting quantities.
* The certified costs refer to these specified arithmetic, finite-table and scan routines. They are independent of the runtime of Lean's evaluator. The project proves no general compiler from these routines to one `PolyStack` machine or a Turing machine. The proposition `PZK.Theorem10_1` in [Statement.lean](Statement.lean) restricts the source to stack access. Its conditional reduction lemmas remain available separately. The unconditional result is `PZK.Compiled.theorem_10_1`.

The upper inclusion for arbitrary effectively described games up to renaming is [EffectiveClass.lean](EffectiveClass.lean). For the constructed programs, `Source.upper` in [SharpGames.lean](SharpGames.lean) also proves directly that any recognized language must coincide with the one enumerated by its fixed code. The theorem `PZK.Compiled.every_model` supplies the same sharp witnesses and the same threshold for every class containing those witnesses and contained in the union of the effective and constructed classes. This makes the scope of the result under changes in verifier representation explicit.

## Proof guide

| Step | Lean entry points |
| --- | --- |
| Reduce an arbitrary RE language to a binary program with a linear length bound | [InputTransducer.lean](InputTransducer.lean), [IndexedSource.lean](IndexedSource.lean) |
| Bound the number of addresses and bind the input with a distance code | [AddressSize.lean](AddressSize.lean), [PrimeCode.lean](PrimeCode.lean), [InputPredicate.lean](InputPredicate.lean), [InputBinding.lean](InputBinding.lean) |
| Extract consistent integer data from the carry, digit and tuple tests | [InputExperiment.lean](InputExperiment.lean), [InputRecovery.lean](InputRecovery.lean), [InputPlan.lean](InputPlan.lean) |
| Test sparse group products and pass to a common matrix model | [SparseOpDeck.lean](SparseOpDeck.lean), [SparseFrame.lean](SparseFrame.lean), [DummyJoint.lean](DummyJoint.lean) |
| Combine the internal structural tests with the indexed external addresses | [DummyFamily.lean](DummyFamily.lean), [DummyStructure.lean](DummyStructure.lean), [DummyExternal.lean](DummyExternal.lean), [DummyGeometry.lean](DummyGeometry.lean) |
| Extract halting from a vanishing-loss sequence, giving a gap uniform in the instance and dimension | [DummyHalt.lean](DummyHalt.lean), [QuantumGap.lean](QuantumGap.lean), [IndexedSource.lean](IndexedSource.lean) |
| Count multiplicities, allocate dyadic slots, and convert the compact test tape to parity rows | [ResampleList.lean](ResampleList.lean), [TestResample.lean](TestResample.lean), [TestCompiler.lean](TestCompiler.lean), [TypedSource.lean](TypedSource.lean) |
| Construct the five-share blocks, labels and masked perfect strategy, including Lemma 10.5 | [BlockGame.lean](BlockGame.lean), [StrategyExtension.lean](StrategyExtension.lean), [Labels.lean](Labels.lean), [Mix.lean](Mix.lean), [Completeness.lean](Completeness.lean) |
| Recover a strategy for the old game from a strategy for the new game, proving (199) | [Projective.lean](Projective.lean), [Branches.lean](Branches.lean), [Sequential.lean](Sequential.lean), [Recovered.lean](Recovered.lean), [Soundness.lean](Soundness.lean) |
| Prove (197) and (198) with physical names, the retained incidence and a uniform simulator | [PublicProgram.lean](PublicProgram.lean), [OneRound.lean](OneRound.lean), [PerTape.lean](PerTape.lean), [Theorem10_1.lean](Theorem10_1.lean) |

There are several choices of proof and representation here. For the input code, the main route uses a prime between $N$ and $2N$ from Bertrand's theorem and nine radix digits for a symbol. This replaces the extension-field presentation. The structural part uses a reference plan with zero arithmetic ports, while separate indexed tests carry the actual arithmetic probes. This is the reason for the namespace `Dummy`. The proof compresses the distribution of native tests before the bounded parity conversion. It retains at least half of the old mean for every nonnegative test cost. Public names are representative tapes or tape-port pairs, so consecutive numbering of the public support is unnecessary.

The block transformation uses a recovery constant $C=256\cdot 2^{25}\cdot9000^2\cdot16$. For the source threshold $s$, the final threshold is $1-(1-s)/C$. The proof works with arbitrary strategies and then passes to the supremum. It requires no strategy attaining the supremum on a no instance.

## Reproduce the verification

From the extracted `LIN-PZK` directory, use Bash, Git and Lean 4.19.0 through elan.

```bash
sha256sum --quiet -c SHA256SUMS
bash verify.sh
```

The default script obtains the pinned packages and the Mathlib cache. With dependencies already installed, run `bash verify.sh --use-existing-cache`. The source package excludes compiled objects and external caches. The recorded run used Lake with local copies of the pinned dependencies and incremental builds. Mathlib is locked to commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The included dependency-trace check was also run separately in the same Lake environment.

* [audit/build.txt](audit/build.txt) records the Lake build. The retained lint warnings come from the supplied reference.
* [CheckAxioms.lean](CheckAxioms.lean) prints the main statement and checks the transitive foundations of all local logical declarations. The only allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.
* [Replay.lean](Replay.lean) rebuilds the local kernel environment from external imports and replays each logical declaration. Compiler-generated unsafe and partial implementations are omitted, with a check that no logical declaration references one. [audit/verify.txt](audit/verify.txt) contains the two check results.
* [audit/reference.tsv](audit/reference.tsv) maps each of the 1,186 reused modules to its exact path and SHA-256 digest inside the supplied reference. These files are byte-identical to the originals. There are 229 additional proof modules and one aggregate import, [PZK.lean](PZK.lean). The three audit programs are separate.

### Input digests

| Input | SHA-256 |
| --- | --- |
| LIN-Optimal-PZK(1).pdf | `73460d95fd4a448b8777621e62abe421a88634f2cb2d869903b5b7bf2f0c4af1` |
| LinearTestFormalization.zip | `e70bcd08eff1259d7429234e1c1ea13d3e379787b04971349ed9ce326d3949e9` |
| entangled_game_repaired(1).pdf | `ab20a5866841c3151a016efaa6f49533f07c8eb8f2732d3c1cf6745b6a51c82c` |

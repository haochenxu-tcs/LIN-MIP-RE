import PZK
import Lean

/-! Show dependency paths in the proof term of Theorem 10.1.
We follow constants from both types and values and stop at external
libraries. Each listed destination must actually be reachable. -/
open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut localNames : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`LinearTest).isPrefixOf m || (`Advance).isPrefixOf m ||
       (`Recovery).isPrefixOf m || d.constants.any (fun c => (`PZK).isPrefixOf c.name) then
      for c in d.constants do localNames := localNames.insert c.name
  let root := `PZK.Compiled.theorem_10_1
  let mut todo := #[root]
  let mut parent : NameMap Name := {}
  parent := parent.insert root root
  let mut j := 0
  while h : j < todo.size do
    let n := todo[j]
    j := j+1
    let some c := env.find? n | throwError "Declaration missing: {n}"
    for v in c.getUsedConstantsAsSet do
      if localNames.contains v && !parent.contains v then
        parent := parent.insert v n
        todo := todo.push v
  IO.println s!"{todo.size} reachable declarations in the selected modules, including the root."
  for n in [`PZK.Compiled.sharp_lower, `PZK.upper, `PZK.Compiled.register_upper,
      `PZK.Input.Index.languages, `PZK.Input.Index.Parameters.exists_params,
      `PZK.Input.Index.Dummy.perfect, `PZK.Input.Index.Dummy.soundness,
      `PZK.Input.Index.Dummy.of_readout, `PZK.Input.Experiment.sound,
      `PZK.lemma_10_5, `PZK.Blocks.recover_strategy,
      `PZK.TapeRecord.Public.exact, `PZK.Compiled.Program.Round.law,
      `PZK.Compiled.Program.Round.grade, `PZK.Compiled.Program.lengths,
      `PZK.Compiled.Program.everyTape, `PZK.Input.Index.Parameters.total,
      `PZK.Input.Index.MaskRuntime.run_le, `PZK.Input.Index.Budget.deckRun_le,
      `PZK.SparseOp.Deck.read_matrices, `PZK.TestResample.sequence,
      `PZK.Input.Index.Dummy.colors, `PZK.Input.Index.Parameters.src_eq,
      `PZK.Input.Work.query_spec, `PZK.Input.Index.Parameters.choose_eq,
      `PZK.Compiled.Program.verifier_time, `PZK.Compiled.Program.simulator_time,
      `PZK.Compiled.Program.Round.start_port, `PZK.TapeRecord.total_poly] do
    let mut v := n
    let mut path := [n]
    while v != root do
      let some p := parent.find? v | throwError "No dependency path to {n}"
      path := p :: path
      v := p
    IO.println (String.intercalate " → " (path.map Name.toString))
  IO.println "PASS proof dependencies"

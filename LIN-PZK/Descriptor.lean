import Local
import BlockGame
import Names

/-! The public row record, before consecutive indices are assigned to the
distinct row and variable names. -/
namespace PZK
open LinearTest.Game

noncomputable def descriptor (G : LCS) (q : Blocks.Row G) : Record :=
  ⟨Names.row G q,
   fun i => if h : i.val < Blocks.width G q then
     Names.variableCode G (Blocks.decode G (Blocks.port G q ⟨i.val,h⟩)) else 0,
   decide (Blocks.width G q = 1), Blocks.rhs G q⟩

end PZK

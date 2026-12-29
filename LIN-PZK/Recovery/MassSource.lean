import Recovery.MassOriginal
import LinearTest.RepairSource

/-! # The original source on three pair copies -/
noncomputable section
namespace LinearTest.PanelRepair.Atlas
open Star Pruning
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {L X : Type} [Group L] [MulAction L X]
    [Fintype X] [Nonempty X] (P : Atlas p L X)

def source : Repair.Source p where
  F := F X
  V := P.V
  E := E X
  H := P.geometry
  U v := (P.j v.1).U
  C v := P.original v.1 v.2

end LinearTest.PanelRepair.Atlas

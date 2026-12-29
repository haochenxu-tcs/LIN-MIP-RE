import Recovery.GeoPhysical
import Recovery.GeoOrigins
import Recovery.MassAux

/-! # Original matched charts and torsors on all three labelled pair spaces -/
noncomputable section
namespace LinearTest.PanelRepair.Atlas
variable {p m : ℕ} [Fact p.Prime] {L X : Type} [Group L] [MulAction L X]
    [Fintype X] [Nonempty X] (P : Atlas p L X)

def assembly (hd : ∀ i, p ≤ Fintype.card (P.j i).U ∧ Fintype.card (P.j i).U ≤ p^m) :
    P.source.Assembly m :=
  (P.physical hd).assemble P.no_loop P.erase_flip P.braid

end LinearTest.PanelRepair.Atlas

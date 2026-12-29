import Recovery.MassSource
import Recovery.MassAux
import Recovery.GeoRaw

/-! # The symmetry hypothesis of the repaired code in atlas coordinates -/
noncomputable section
namespace LinearTest.PanelRepair.Atlas
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {L X : Type} [Group L] [MulAction L X]
    [Fintype X] [Nonempty X] (P : Atlas p L X)

def sourceEdges : Fintype P.source.E := inferInstanceAs (Fintype (E X))
def sourceF : MulAction L P.source.F := flagAction L X
def sourceV : MulAction L P.source.V := P.vertexAction
def sourceE : MulAction L P.source.E := edgeAction L X

attribute [local instance] sourceF sourceV sourceE

theorem transports : P.source.Transports L where
  action := P.action
  chart := by
    rintro a ⟨i,v⟩
    refine ⟨id,id,id,fun _ _ => rfl,fun _ _ => rfl,?_⟩
    intro f hf
    obtain ⟨b,w,rfl⟩ := P.source.index_surj _ hf
    have he : a • P.source.idx ⟨i,v⟩ b w = P.source.idx (a • ⟨i,v⟩) b w :=
      Prod.ext ((P.j i).equivariant a v w).symm rfl
    rw [he,P.source.loc_at,P.source.loc_at]
    rfl

end LinearTest.PanelRepair.Atlas

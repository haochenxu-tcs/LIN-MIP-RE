import Advance.UnitMean
import Advance.LineClass

/-! Passing from the algebra with a scalar summand on the halo to the
rectangular shift formula tested by modal rounding. -/
noncomputable section
namespace LinearTest.Path.Halo
open Matrix Finset Equiv PanelRepair ExpanderMass
open scoped Matrix Classical Topology
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
set_option maxHeartbeats 750000

variable {Z I : Type} [Fintype Z] [Fintype I]
  {B : I → Type} [∀ i, Fintype (B i)]
  {L : I → Type} [∀ i, Group (L i)] [∀ i, Fintype (L i)]
  (e : ∀ i, B i ↪ Z) (he : Separate e) (P : ∀ i, Free (L i) (B i))


variable [DecidableEq Z]

include he in
theorem inShifts_columns {M : Matrix Z Z ℂ} (hm : InShifts e P M) :
    columnShifts (fun i => e i) (shifts e P) M := by
  choose c hc using hm.1
  have ht := packet_columns e he P c
  intro i
  have hh : M.submatrix id (e i) = (packet e P c).submatrix id (e i) := by
    ext z x
    change M z (e i x) = packet e P c z (e i x)
    by_cases h : ∃ j, z ∈ Set.range (e j)
    · obtain ⟨j,y,rfl⟩ := h
      rw [← pointColumns_row (e j) M y (e i x),← pointColumns_row (e j) (packet e P c) y
        (e i x),hc j,packet_rows e he P c]
    · have hz : z ∈ missing e := fun j hj => h ⟨j,hj⟩
      have hne : z ≠ e i x := fun hh => hz i ⟨x,hh.symm⟩
      obtain ⟨b,hb⟩ := hm.2
      rw [hb z hz,if_neg hne]
      exact (ambient_zero e (fun j => shiftCombination (P j).act (c j)) z hz (e i x)).symm
  obtain ⟨v,hv⟩ := ht i
  exact ⟨v,hh.trans hv⟩

include he in
theorem mode_from_class [Nonempty Z] {M : Matrix Z Z ℂ} (hm : InShifts e P M)
    (V : Z → Z) :
    mistakes e P V ≤ Internal.delta (pointColumns V) M :=
  mean_mistakes e he P V M (inShifts_columns e he P hm)

end LinearTest.Path.Halo

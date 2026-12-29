import Advance.LineNormal
import Advance.LineClosed
import LinearTest.FrameTransfer
import LinearTest.CorrectionPoints

/-! # The fixed normalizers of the full shift algebra in frame coordinates -/
noncomputable section
namespace LinearTest.Path
open Matrix Finset Equiv Center PanelRepair Filter
open scoped Matrix Classical Topology
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 4096

def pointUnitary {Z : Type} [Fintype Z] [DecidableEq Z] (V : Perm Z) :
    unitaryGroup Z ℂ := ⟨pointColumns V,pointColumns_unitary _⟩

theorem pointUnitary_inv {Z : Type} [Fintype Z] [DecidableEq Z] (V : Perm Z) :
    pointUnitary V⁻¹ = (pointUnitary V)⁻¹ := by
  apply Subtype.ext
  exact (pointColumns_adjoint V).symm

variable {I Z : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (Z i)]
    [∀ i, DecidableEq (Z i)] {X A : ∀ i, I i → Type}
    [∀ i j, Fintype (X i j)] [∀ i j, Fintype (A i j)] [∀ i j, CommGroup (A i j)]
    {e : ∀ i j, X i j ↪ Z i} {P : ∀ i j, Free (A i j) (X i j)}
    {Y : ∀ i, Perm (Z i)}

theorem to_frame_normalizer
    (hn : ∀ t : ℝ, 0 < t → ∀ᶠ i in atTop, NormalizesShifts (e i) (P i) (Y i) t) :
    Frame.Normalizes atTop (fun i => shiftAlgebra (e i) (P i))
      (fun i => pointUnitary (Y i)) := by
  intro s hs _
  obtain ⟨δ,_,hd,ha⟩ := Expand.slow_eventually (l:=atTop) le_rfl
    (fun i t => NormalizesShifts (e i) (P i) (Y i) t) hn
  let V := fun i => (pointUnitary (Y i) * s i * (pointUnitary (Y i))⁻¹).val
  have hex (i) : ∃ M ∈ shiftAlgebra (e i) (P i),
      NormalizesShifts (e i) (P i) (Y i) (δ i) → Internal.delta (V i) M ^ 2 ≤ δ i := by
    by_cases h : NormalizesShifts (e i) (P i) (Y i) (δ i)
    · obtain ⟨M,hm,_,hb⟩ := (h (s i).val (hs i)).1 (unitary_bound (s i))
      exact ⟨M,hm,fun _ => hb⟩
    · exact ⟨0,(shiftAlgebra (e i) (P i)).zero_mem,fun h' => (h h').elim⟩
  choose M hm hb using hex
  refine ⟨M,hm,?_⟩
  have hu := hd.sqrt
  rw [Real.sqrt_zero] at hu
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hu
  filter_upwards [ha] with i hi
  exact Real.le_sqrt_of_sq_le (hb i hi)

end LinearTest.Path

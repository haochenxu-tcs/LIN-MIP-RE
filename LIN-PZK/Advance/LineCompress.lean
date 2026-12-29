import LinearTest.FrameTransfer
import LinearTest.CorrectionPoints

/-! # Restriction of corrected signs to the old diagonal coordinates -/
noncomputable section
namespace LinearTest.Path
open Matrix Finset Equiv Filter Atom Correction
open scoped Matrix Classical Topology
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 4096

variable {n A : Type} [Fintype n] [DecidableEq n] [Fintype A] [DecidableEq A]
  {r : A → ℕ}

theorem frame_sign {C : Subalgebra ℂ (Matrix n n ℂ)}
    (e : n ≃ Pt r) (V : U r) (hr : ∀ a, 0 < r a)
    (hz : ∀ B, B ∈ C.map (Frame.change e V) ↔ ∃ f, B = diagA r f)
    (s : unitaryGroup n ℂ) (hs : s.val ∈ C) (hh : s.val.IsHermitian) :
    ∃ σ, Frame.map e V s = signU r σ := by
  obtain ⟨f,hf⟩ := (hz _).mp (Subalgebra.mem_map.mpr ⟨s.val,hs,rfl⟩)
  rw [Frame.change_unitary] at hf
  have h : s*s = 1 := by
    apply Subtype.ext
    change s.val * s.val = 1
    have hu : s.valᴴ * s.val = 1 := s.property.1
    rw [hh.eq] at hu
    exact hu
  have h' := congrArg (Frame.map e V) h
  rw [map_mul,map_one] at h'
  have hsq : diagA r f * diagA r f = 1 := by
    rw [← hf]
    exact congrArg Subtype.val h'
  have hf' (a : A) : f a = 1 ∨ f a = -1 := by
    let x : Pt r := ⟨a,⟨0,hr a⟩⟩
    have hx := congrArg (fun M => M x x) hsq
    simp [diagA,x,Matrix.diagonal_mul_diagonal] at hx
    exact sq_eq_one_iff.mp (by rw [sq];exact hx)
  refine ⟨fun a => decide (f a = 1),Subtype.ext ?_⟩
  rw [hf]
  change diagA r f = diagA r (signs _)
  apply congrArg (diagA r)
  funext a
  rcases hf' a with ha|ha <;> norm_num [signs,ha]

theorem frobenius_cut {Y Z : Type} [Fintype Y] [Fintype Z] (j : Y → Z)
    (hj : Function.Injective j) (M : Matrix Y Y ℂ) (N : Matrix Z Z ℂ)
    (h : ∀ x y, M x y = N (j x) (j y)) :
    ‖M‖^2 ≤ ‖N‖^2 := by
  simp only [HS.sq_entries,h]
  have hh (f : Z → ℝ) (hf : ∀ z, 0 ≤ f z) : ∑ y, f (j y) ≤ ∑ z, f z := by
    rw [← sum_image hj.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hf i)
  refine le_trans ?_ (hh (fun z => ∑ z', ‖N z z'‖^2) (fun z =>
    sum_nonneg fun _ _ => sq_nonneg _))
  exact sum_le_sum fun y _ => hh (fun z => ‖N (j y) z‖^2) (fun _ => sq_nonneg _)

theorem distance_cut (V : U r) (k : ℕ) (s t : Option A → Bool) :
    ‖(V * signU r (s ∘ some) * V⁻¹).val - (signU r (t ∘ some)).val‖^2 ≤
    ‖(expandU r k V * signU (extend r k) s * (expandU r k V)⁻¹).val -
      (signU (extend r k) t).val‖^2 := by
  have he {B : Type} [Fintype B] [DecidableEq B] {d : B → ℕ} (Y : U d) (u v : B → Bool) :
      ‖(Y * signU d u * Y⁻¹).val - (signU d v).val‖ =
      ‖Y.val * diagA d (signs u) - diagA d (signs v) * Y.val‖ := by
    rw [← HS.right Y (_ - _),Matrix.sub_mul]
    change ‖(Y * signU d u * Y⁻¹ * Y).val - _‖ = _
    rw [inv_mul_cancel_right]
    rfl
  rw [he,he]
  apply frobenius_cut _ (old_injective r k)
  intro x y
  simp [diagA,Matrix.mul_diagonal,Matrix.diagonal_mul,expandU_old]
  rfl

end LinearTest.Path

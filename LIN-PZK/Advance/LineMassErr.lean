import Advance.LineMatch

/-! # The unpaired mass in one source component -/
noncomputable section
namespace LinearTest.Path
open Matrix Finset Equiv Center PanelRepair
open scoped Matrix Classical BigOperators
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
set_option maxHeartbeats 500000
variable {X Y Z A : Type} [Fintype X] [Fintype Y] [Fintype Z] [Group A] [Fintype A]

open ExpanderMass
omit [Fintype Z] in
theorem matched_mass_lower [Nonempty X] (e : X ↪ Z) (f : Y ↪ Z) (U : Perm Z)
    (p : Perm X) (q : Perm Y) {δ : ℝ} (h : metric e f U p q ≤ δ) :
    (Fintype.card X : ℝ) - ‖matchedBlock e f U‖^2 ≤ δ * Fintype.card X := by
  rw [metric,density,div_le_iff₀ (by positivity : (0:ℝ) < Fintype.card X)] at h
  refine le_trans ?_ h
  let D := fun x => ∃ y, U (e x) = f y ∧ U (e (p x)) = f (q y)
  have hpoints : points {x | ¬D x} = univ.filter (fun x => ¬D x) := by ext; simp
  have hn : ((points {x | ¬D x}).card : ℝ) = ∑ x, if ¬D x then (1:ℝ) else 0 := by
    rw [hpoints,← sum_filter]
    simp
  have hh : (Fintype.card X:ℝ) = ∑ _ : X, (1:ℝ) := by simp
  rw [hn,HS.sq_entries,sum_comm,hh,← sum_sub_distrib]
  refine sum_le_sum fun x _ => ?_
  by_cases hx : D x
  · rw [if_neg (not_not.mpr hx),sub_nonpos]
    obtain ⟨y,hy,_⟩ := hx
    refine le_trans ?_ (single_le_sum (f:=fun y => ‖matchedBlock e f U y x‖^2)
      (fun _ _ => sq_nonneg _) (mem_univ y))
    simp [matchedBlock,hy]
  · rw [if_pos hx]
    exact sub_le_self _ (sum_nonneg (fun _ _ => sq_nonneg _))

theorem matrix_sub_sq (T V : Matrix Y X ℂ) :
    ‖T-V‖^2 = ‖T‖^2 + ‖V‖^2 - 2*(Tᴴ * V).trace.re := by
  have h : (Vᴴ*T).trace.re=(Tᴴ*V).trace.re := by
    rw [← Complex.conj_re (Tᴴ*V).trace,← Complex.star_def,← trace_conjTranspose,
      conjTranspose_mul,conjTranspose_conjTranspose]
  rw [HS.sq_trace,HS.sq_trace,HS.sq_trace,conjTranspose_sub,Matrix.sub_mul,
    Matrix.mul_sub,Matrix.mul_sub,trace_sub,trace_sub,trace_sub,
    Complex.sub_re,Complex.sub_re,Complex.sub_re,h]
  ring

theorem matched_trace (e : X ↪ Z) (f : Y ↪ Z) (U : Perm Z) (W : Matrix Y X ℂ) :
    ((pointColumns f * W * (pointColumns e)ᴴ)ᴴ * pointColumns U).trace =
      (Wᴴ * matchedBlock e f U).trace := by
  rw [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_mul,
    Matrix.mul_assoc,trace_mul_comm (pointColumns e),Matrix.mul_assoc,Matrix.mul_assoc,
    pointColumns_mul]
  have he : (pointColumns f)ᴴ * pointColumns (U ∘ e) = matchedBlock e f U := by
    ext y x
    rw [pointColumns_row]
    rfl
  rw [he]

end LinearTest.Path

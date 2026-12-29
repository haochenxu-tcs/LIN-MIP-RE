import Recovery.AlgebraRate
import Recovery.AlgebraCompact

/-! # Orthogonalization at zero energy

Take a minimizer on the compact set of admissible families. The positive
error estimates with arbitrarily large reweighting budgets force both
the energy and the excess coverage defect of that minimizer to vanish.
-/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset
open scoped Matrix
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace

variable {I J m : Type} [Fintype I] [DecidableEq I] [Fintype J] [Nonempty J]
  [Fintype m] [DecidableEq m] {q : I → Matrix m m ℂ}

private theorem small_error (d : ℕ) {x : ℝ} (hx : 0 < x) :
    ∃ t : ℝ, 1 ≤ t ∧ 108 / Real.sqrt t < x ∧ 3 / Real.sqrt t * d < x := by
  let r : ℝ := 1 + ((108:ℝ) + 3 * (d:ℝ)) / x
  have hr : 1 ≤ r := le_add_of_nonneg_right (div_nonneg (by positivity) hx.le)
  have heq : x * r = x + 108 + 3 * d := by
    unfold r
    rw [mul_add,mul_one,mul_div_cancel₀ _ hx.ne',add_assoc]
  have hd : 0 < r := zero_lt_one.trans_le hr
  refine ⟨r^2,one_le_pow₀ hr,?_⟩
  rw [Real.sqrt_sq hd.le,div_lt_iff₀ hd,div_mul_eq_mul_div,div_lt_iff₀ hd]
  exact ⟨by linarith only [heq,hx,Nat.cast_nonneg (α:=ℝ) d],
    by linarith only [heq,hx]⟩

theorem orthogonalize_zero (hq : ∀ i, Projection (q i))
    (hsize : (∑ i, (q i).trace.re) ≤ 3 * Fintype.card m)
    (u : J → unitaryGroup m ℂ) (hs : totalDefect u q = 0) :
    ∃ V : I → Matrix m m ℂ, Orthogonalizes q V ∧
      (1-∑ i, initialProj V i).trace.re ≤ deficiency (positive_sum hq) ∧
      totalDefect u V = 0 ∧ totalDefect u (initialProj V) = 0 := by
  let score := fun V : I → Matrix m m ℂ => max (totalDefect u V)
    ((1-∑ i, initialProj V i).trace.re - deficiency (positive_sum hq))
  have hc : Continuous score :=
    (continuous_defect u).max (continuous_loss.sub continuous_const)
  have health (t : ℝ) (ht : 1 ≤ t) :=
    orthogonalize_exp hq hsize u (t:=t) (by rw [hs];exact (Real.exp_pos _).le) ht
  have hn : Set.Nonempty {V | Orthogonalizes q V} := by
    obtain ⟨V,hV,_⟩ := health 1 le_rfl
    exact ⟨V,hV⟩
  obtain ⟨V,hV,hmin⟩ := (compact_families q).exists_isMinOn hn hc.continuousOn
  have hzero : score V ≤ 0 := by
    by_contra! hv
    obtain ⟨t,ht,h1,h2⟩ := small_error (Fintype.card m) hv
    obtain ⟨W,hW,hm,he,_⟩ := health t ht
    have hl : score W < score V :=
      max_lt (he.trans_lt h1) ((sub_le_iff_le_add'.mpr hm).trans_lt h2)
    exact not_lt.mpr (hmin hW) hl
  obtain ⟨h1,h2⟩ := max_le_iff.mp hzero
  have he := le_antisymm h1 (total_nonneg u V)
  have hi := Orthogonalizes.initial_energy hV u
  change totalDefect u (initialProj V) ≤ 4 * totalDefect u V at hi
  rw [he,mul_zero] at hi
  exact ⟨V,hV,sub_nonpos.mp h2,he,le_antisymm hi (total_nonneg u _)⟩

/-- ALT Proposition 3.5 including its exact zero-error convention.
The input and output energies are normalized. Trace loss is written
in raw units, so its error is proportional to the ambient dimension. -/
theorem orthogonalize_full (hq : ∀ i, Projection (q i))
    (hsize : (∑ i, (q i).trace.re) ≤ 3 * Fintype.card m)
    (u : J → unitaryGroup m ℂ) {s : ℝ} (hs : totalDefect u q ≤ s)
    (hu : s ≤ Real.exp (-48)) :
    ∃ V : I → Matrix m m ℂ, Orthogonalizes q V ∧
      (1-∑ i, initialProj V i).trace.re ≤ deficiency (positive_sum hq) +
        3 / Real.sqrt (Real.log (1/s)/48) * Fintype.card m ∧
      totalDefect u V ≤ 108 / Real.sqrt (Real.log (1/s)/48) ∧
      totalDefect u (initialProj V) ≤ 432 / Real.sqrt (Real.log (1/s)/48) := by
  rcases ((total_nonneg u q).trans hs).eq_or_lt with h|h
  · subst s
    obtain ⟨V,hv,hm,he,hi⟩ := orthogonalize_zero hq hsize u
      (le_antisymm hs (total_nonneg u _))
    exact ⟨V,hv,by simpa using hm,by simp [he],by simp [hi]⟩
  · exact orthogonalize_log hq hsize u hs h hu

end LinearTest.Internal.Improvement

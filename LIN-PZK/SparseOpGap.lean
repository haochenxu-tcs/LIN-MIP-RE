import LinearTest.UniformFilter
import LinearTest.Adjoint

/-!
# A common spectral gap for all finite quotients

Squared versions of the displacement estimate in (141) and its
consequences for the two actions used in Lemma 6.5. No choices in this
file depend on an address list or on a unitary assignment.
-/
noncomputable section
namespace PZK.SparseOp

open LinearTest Filter Finset Matrix
open scoped Matrix Topology BigOperators
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {Γ I : Type} [Group Γ] [Fintype I]

/-- The right side uses the sum over a fixed tuple of generators. -/
def Gap (S : I → Γ) (K : ℝ) : Prop :=
  ∀ (Y : Type) [Fintype Y] (π : Γ →* (EuclideanSpace ℂ Y ≃ₗᵢ[ℂ] EuclideanSpace ℂ Y))
    (v : EuclideanSpace ℂ Y) (h : Γ),
    ‖π h v - v‖^2 ≤ K * ∑ i, ‖π (S i) v - v‖^2

theorem gap_of_property (S : I → Γ) (hg : Subgroup.closure (Set.range S) = ⊤)
    (ht : RelativeT.Property Γ ⊤) : ∃ K : ℝ, 0 < K ∧ Gap S K := by
  classical
  by_contra! bad
  have ex (n : ℕ) := bad (((n:ℝ)+1)^2) (by positivity)
  unfold Gap at ex
  push_neg at ex
  choose Y fY π v h he using ex
  let e := fun n g => ‖π n g (v n) - v n‖
  have pos (n) : 0 < e n (h n) := by
    apply lt_of_le_of_ne (norm_nonneg _)
    intro hz
    have hb := he n
    rw [← hz,zero_pow (by decide)] at hb
    exact (not_lt_of_ge (mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _))) hb
  let w := fun n => (e n (h n) : ℂ)⁻¹ • v n
  have hw (n g) : ‖π n g (w n) - w n‖ = e n g / e n (h n) := by
    rw [show w n = (e n (h n) : ℂ)⁻¹ • v n from rfl,
      map_smul,← smul_sub,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (pos n).le,
      div_eq_inv_mul]
  have tiny (i : I) : Tendsto (fun n => ‖π n (S i) (w n) - w n‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [hw,div_le_div_iff₀ (pos n) (by positivity),one_mul,mul_comm]
    have hs : e n (S i)^2 ≤ ∑ j, e n (S j)^2 :=
      single_le_sum (f := fun j => e n (S j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
    apply le_of_sq_le_sq _ (pos n).le
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans (he n).le
  have H := UniformT.uniform ht π w
    (UniformT.pointwise hg π w (by rintro _ ⟨i,rfl⟩; exact tiny i)) h
  have one : Tendsto (fun n => ‖π n (h n) (w n) - w n‖) atTop (𝓝 1) := by
    simpa only [hw,div_self (pos _).ne'] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1))
  exact zero_ne_one (tendsto_nhds_unique H one)

theorem Gap.push {S : I → Γ} {K : ℝ} (gap : Gap S K) {F : Type} [Group F]
    (q : Γ →* F) (hq : Function.Surjective q) : Gap (q ∘ S) K := by
  intro Y fY π v h
  obtain ⟨g,rfl⟩ := hq h
  exact gap Y (π.comp q) v g

theorem Gap.adjoint {S : I → Γ} {K : ℝ} (gap : Gap S K)
    {m : Type} [Fintype m] [DecidableEq m] (π : Γ →* unitaryGroup m ℂ)
    (P : Matrix m m ℂ) (h : Γ) :
    ‖(π h).val * P - P * (π h).val‖^2 ≤
      K * ∑ i, ‖(π (S i)).val * P - P * (π (S i)).val‖^2 := by
  simpa only [MonoidHom.comp_apply,Adjoint.norm_move] using
    gap (m × m) (Adjoint.rep.comp π) (Adjoint.vec P) h


section Translation

variable {F m : Type} [Group F] [Fintype F] [Fintype m]

private def shift (m : Type) [Fintype m] :
    F →* (EuclideanSpace ℂ (F × m × m) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (F × m × m)) where
  toFun g := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    (Equiv.prodCongr (Equiv.mulLeft g) (Equiv.refl _))
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro v
    apply PiLp.ext
    intro i
    change v ((1:F)⁻¹ * i.1,i.2) = v i
    rw [inv_one,one_mul]
  map_mul' g h := by
    apply LinearIsometryEquiv.ext
    intro v
    apply PiLp.ext
    intro i
    change v ((g*h)⁻¹ * i.1,i.2) = v (h⁻¹ * (g⁻¹ * i.1),i.2)
    rw [_root_.mul_inv_rev,mul_assoc]

private def pack (A : F → Matrix m m ℂ) : EuclideanSpace ℂ (F × m × m) :=
  (WithLp.equiv 2 _).symm (fun i => A i.1 i.2.1 i.2.2)

private theorem shift_norm (A : F → Matrix m m ℂ) (g : F) :
    ‖shift m g (pack A) - pack A‖^2 =
      ∑ t, ‖A (g*t) - A t‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  apply Fintype.sum_equiv (Equiv.mulLeft g).symm
  intro t
  change _ = ‖A (g * (g⁻¹ * t)) - A (g⁻¹ * t)‖^2
  rw [mul_inv_cancel_left,norm_sub_rev,HS.sq_entries,Fintype.sum_prod_type]
  rfl

theorem Gap.translate {S : I → F} {K : ℝ} (gap : Gap S K)
    (A : F → Matrix m m ℂ) (h : F) :
    (𝔼 t, ‖A (h*t) - A t‖^2) ≤ K * ∑ i, 𝔼 t, ‖A (S i*t) - A t‖^2 := by
  have H := gap _ (shift m) (pack A) h
  simp only [shift_norm] at H
  simp only [Fintype.expect_eq_sum_div_card,← sum_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right H (by positivity)

/-- Control the mean squared pairwise variation without introducing a
matrix-valued mean or selecting a basepoint. -/
theorem Gap.variation {S : I → F} {K : ℝ} (gap : Gap S K) (A : F → Matrix m m ℂ) :
    (𝔼 u, 𝔼 t, ‖A u - A t‖^2) ≤ K * ∑ i, 𝔼 t, ‖A (S i*t) - A t‖^2 := by
  have H := expect_le_expect (s := univ) (fun h _ => gap.translate A h)
  rw [Fintype.expect_const,expect_comm] at H
  rw [expect_comm]
  refine le_trans (expect_le_expect fun t _ => le_of_eq ?_) H
  exact Fintype.expect_equiv (Equiv.mulRight t).symm _ _ (fun u => by simp)

end Translation

end PZK.SparseOp

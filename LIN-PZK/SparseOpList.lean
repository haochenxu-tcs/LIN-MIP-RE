import SparseOpGenerator
import SparseMatch

/-!
# List correction in §6.4

The unknown common right factor is eliminated by passing directly to
pairwise differences. The same correction applies to every address law
whose matched products obey (64), with no bound on address multiplicities.
-/
noncomputable section
namespace PZK.SparseOp

open LinearTest LinearTest.Correction Finset Matrix
open scoped Matrix BigOperators
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {F n d I : Type} [Group F] [Fintype F] [Fintype n] [DecidableEq n]
  [Fintype d] [DecidableEq d] [Fintype I]

def twist (ρ : F →* unitaryGroup d ℂ) (W : F → unitaryGroup d ℂ)
    (t : F) : Matrix d d ℂ := ((ρ t)⁻¹).val * (W t).val

omit [Fintype F] in
theorem norm_twist (ρ : F →* unitaryGroup d ℂ) (W : F → unitaryGroup d ℂ) (s t : F) :
    ‖twist ρ W (s*t) - twist ρ W t‖ = ‖(W (s*t)).val - (ρ s).val * (W t).val‖ := by
  have eq (g : F) : (ρ g).val * twist ρ W g = (W g).val := by
    have h : (ρ g).val * ((ρ g)⁻¹).val = 1 := (ρ g).property.2
    rw [twist,← Matrix.mul_assoc,h,Matrix.one_mul]
  rw [← HS.left (ρ (s*t)) (twist _ _ (s*t) - twist _ _ t),Matrix.mul_sub,eq,map_mul]
  change ‖_ - ((ρ s).val * (ρ t).val) * twist ρ W t‖ = _
  rw [Matrix.mul_assoc,eq]

omit [DecidableEq d] in
private theorem triangle (A B C : Matrix d d ℂ) :
    ‖A - C‖^2 ≤ 2 * ‖A - B‖^2 + 2 * ‖B - C‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub A B C) 2).trans ?_
  linarith only [sq_nonneg (‖A - B‖ - ‖B - C‖)]

omit [Fintype F] in
private theorem compare (ρ : F →* unitaryGroup d ℂ) (W : F → unitaryGroup d ℂ) (s t : F) :
    ‖twist ρ W (s*t) - twist ρ W t‖^2 ≤
      2 * ‖(W (s*t)).val - (W s).val * (W t).val‖^2 + 2 * ‖(ρ s).val - (W s).val‖^2 ∧
    ‖(ρ s).val - (W s).val‖^2 ≤
      2 * ‖twist ρ W (s*t) - twist ρ W t‖^2 + 2 * ‖(W (s*t)).val - (W s).val * (W t).val‖^2 := by
  rw [norm_twist,← HS.right (W t) ((ρ s).val - (W s).val),Matrix.sub_mul]
  constructor
  · rw [norm_sub_rev ((ρ s).val * (W t).val)]
    exact triangle _ _ _
  · rw [norm_sub_rev (W (s*t)).val ((ρ s).val * (W t).val)]
    exact triangle _ _ _

omit [Fintype F] in
private theorem pad_product (U : F → unitaryGroup n ℂ) (T : Matrix d n ℂ)
    (hT : Tᴴ * T = 1) (s t : F) :
    ‖(pad T hT (U (s*t))).val - (pad T hT (U s)).val * (pad T hT (U t)).val‖ =
    ‖(U (s*t)).val - (U s).val * (U t).val‖ := by
  change ‖_ - (pad T hT (U s) * pad T hT (U t)).val‖ = _
  rw [← map_mul]
  exact pad_norm T hT _ _

theorem translation_sum (U : F → unitaryGroup n ℂ) (S : I → F)
    (ρ : F →* unitaryGroup d ℂ) (T : Matrix d n ℂ) (hT : Tᴴ * T = 1)
    {e : ℝ} (h : ∀ i, ‖(ρ (S i)).val - (pad T hT (U (S i))).val‖^2 ≤ e) :
    let A := twist ρ (fun g => pad T hT (U g))
    (∑ i, 𝔼 t, ‖A (S i*t) - A t‖^2) ≤
      2 * (∑ i, defect U (S i)) + 2 * Fintype.card I * e := by
  intro A
  have he : 2 * Fintype.card I * e = ∑ _i : I, 2 * e := by
    rw [sum_const,card_univ,nsmul_eq_mul,mul_comm (2:ℝ),mul_assoc]
  rw [he,mul_sum,← sum_add_distrib]

  refine sum_le_sum fun i _ => ?_
  rw [defect,mul_expect,← Fintype.expect_const (ι := F) (2*e),← expect_add_distrib]
  refine expect_le_expect fun t _ => ?_
  have hb := (compare ρ (fun g => pad T hT (U g)) (S i) t).1
  rw [pad_product] at hb
  exact hb.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h i) (by norm_num)))

theorem variation_bound (U : F → unitaryGroup n ℂ) (S : I → F)
    {K : ℝ} (k0 : 0 ≤ K) (gap : Gap S K)
    (ρ : F →* unitaryGroup d ℂ) (T : Matrix d n ℂ) (hT : Tᴴ * T = 1)
    {e : ℝ} (h : ∀ i, ‖(ρ (S i)).val - (pad T hT (U (S i))).val‖^2 ≤ e) :
    let A := twist ρ (fun g => pad T hT (U g))
    (𝔼 u, 𝔼 t, ‖A u - A t‖^2) ≤
      K * (2 * (∑ i, defect U (S i)) + 2 * Fintype.card I * e) := by
  intro A
  refine (gap.variation A).trans (mul_le_mul_of_nonneg_left (translation_sum U S ρ T hT h) k0)

/-- The two injectivity conditions, with no requirement on the left
factors, are the only combinatorial input here. -/
theorem list_bound (U : F → unitaryGroup n ℂ) (S : I → F)
    {K : ℝ} (k0 : 0 ≤ K) (gap : Gap S K)
    (ρ : F →* unitaryGroup d ℂ) (T : Matrix d n ℂ) (hT : Tᴴ * T = 1)
    {e : ℝ} (he : ∀ i, ‖(ρ (S i)).val - (pad T hT (U (S i))).val‖^2 ≤ e)
    {N : ℕ} (h k : Fin N → F) (hk : Function.Injective k)
    (hp : Function.Injective (fun i => h i * k i)) (hc : Fintype.card F = 168*N) :
    (𝔼 i, ‖(ρ (h i)).val - (pad T hT (U (h i))).val‖^2) ≤
      1344 * (K * (2 * (∑ i, defect U (S i)) + 2 * Fintype.card I * e)) +
      2 * (𝔼 i, ‖(U (h i*k i)).val - (U (h i)).val * (U (k i)).val‖^2) := by
  let W := fun g => pad T hT (U g)
  have ha := SparseMatch.variation h k hk hp hc (twist ρ W)
  have hb := variation_bound U S k0 gap ρ T hT he
  have hd := expect_le_expect (s := univ) (fun i _ => (compare ρ W (h i) (k i)).2)
  simp only [W,pad_product,expect_add_distrib,← mul_expect] at hd
  unfold W at ha
  dsimp only at hb
  refine hd.trans (add_le_add ?_ le_rfl)
  linarith only [ha,mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 672)]

end PZK.SparseOp

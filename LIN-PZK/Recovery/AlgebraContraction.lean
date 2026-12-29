import Recovery.AlgebraSelection
import Recovery.AlgebraLipschitz

/-! # Energy comparison for the Gram matrix and for restriction -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset
open scoped Matrix ComplexOrder BigOperators
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {m n J : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [Fintype J] [Nonempty J] {C : Matrix n m ℂ}

theorem norm_star_m (X : Matrix n m ℂ) : ‖Xᴴ‖ = ‖X‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [HS.sq_trace,HS.sq_trace,conjTranspose_conjTranspose,trace_mul_comm]

theorem flip_bound (hc : (1-Cᴴ*C).PosSemidef) : (1-C*Cᴴ).PosSemidef := by
  have h1 := hc.mul_mul_conjTranspose_same C
  have h2 := posSemidef_conjTranspose_mul_self (1-C*Cᴴ)
  rw [conjTranspose_sub,conjTranspose_mul,conjTranspose_conjTranspose,
    conjTranspose_one,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.one_mul] at h2
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul] at h1
  convert h2.add h1 using 1
  simp only [Matrix.mul_assoc]
  abel

theorem contract_left {l : Type} [Fintype l] [DecidableEq l]
    (hc : (1-Cᴴ*C).PosSemidef) (X : Matrix m l ℂ) : ‖C*X‖ ≤ ‖X‖ := by
  have h := tr_pos (hc.conjTranspose_mul_mul_same X)
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,trace_sub,Complex.sub_re] at h
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [HS.sq_trace,HS.sq_trace,conjTranspose_mul]
  simp only [Matrix.mul_assoc] at h ⊢
  exact sub_nonneg.mp h

theorem contract_right {l : Type} [Fintype l] [DecidableEq l]
    (hc : (1-Cᴴ*C).PosSemidef) (X : Matrix l n ℂ) : ‖X*C‖ ≤ ‖X‖ := by
  have h : (1-(Cᴴ)ᴴ*Cᴴ).PosSemidef := by rw [conjTranspose_conjTranspose];exact flip_bound hc
  rw [← norm_star_m (X*C),conjTranspose_mul,← norm_star_m X]
  exact contract_left h Xᴴ

theorem gram_movement (hc : (1-Cᴴ*C).PosSemidef)
    (u : unitaryGroup m ℂ) (v : unitaryGroup n ℂ) :
    ‖bracket u.val (Cᴴ*C)‖^2 ≤ 4 * ‖v.val*C-C*u.val‖^2 := by
  let D := v.val*C-C*u.val
  have h : (1-(Cᴴ)ᴴ*Cᴴ).PosSemidef := by rw [conjTranspose_conjTranspose];exact flip_bound hc
  have h1 : u.val*Dᴴ*v.val=u.val*Cᴴ-Cᴴ*v.val := by
    unfold D
    rw [conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,Matrix.mul_sub,
      ← Matrix.mul_assoc u.val u.valᴴ,show u.val*u.valᴴ=1 from u.property.2,
      Matrix.one_mul,Matrix.sub_mul,Matrix.mul_assoc,Matrix.mul_assoc,
      show v.valᴴ*v.val=1 from v.property.1,Matrix.mul_one]
  have h2 : bracket u.val (Cᴴ*C)=(u.val*Dᴴ*v.val)*C+Cᴴ*D := by
    rw [h1]
    unfold D bracket
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
    abel
  have hl := contract_left h D
  have hr := contract_right hc (u.val*Dᴴ*v.val)
  rw [HS.right,HS.left,norm_star_m] at hr
  rw [h2,show (4:ℝ)=2^2 by norm_num,← mul_pow,two_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add hr hl)) _

theorem restrict_movement (hc : (1-Cᴴ*C).PosSemidef) {P : Matrix m m ℂ}
    (hp : Projection P) (u : unitaryGroup m ℂ) (v : unitaryGroup n ℂ) :
    ‖v.val*(C*P)-C*P*u.val‖^2 ≤
      2 * ‖v.val*C-C*u.val‖^2 + 2 * ‖bracket u.val P‖^2 := by
  let D := v.val*C-C*u.val
  have h1 : v.val*(C*P)-C*P*u.val=D*P+C*bracket u.val P := by
    unfold D bracket
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]
    abel
  have ht := contract_right (C:=P)
    (by rw [hp.herm,hp.square];exact (hp.sub Projection.one (Matrix.mul_one _)).pos) D
  have hu := (norm_add_le (D*P) (C*bracket u.val P)).trans
    (add_le_add ht (contract_left hc _))
  rw [h1]
  change _ ≤ 2 * ‖D‖^2 + _
  linarith only [pow_le_pow_left₀ (norm_nonneg _) hu 2,sq_nonneg (‖D‖-‖bracket u.val P‖)]

end LinearTest.Internal.Improvement

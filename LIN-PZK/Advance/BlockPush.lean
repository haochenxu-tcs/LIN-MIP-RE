import Advance.BlockCompress

/-! # Lower bounds carried by the partial isometries
The direction of the defect is important: it compares uV to Vw. -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup
variable {n J I : Type} [Fintype n] [DecidableEq n] [Fintype J] [Nonempty J]
  [Fintype I] {P B R V : Matrix n n ℂ}


theorem push_projection (hv : Projection (Vᴴ * V))
    (hp : Projection P) (hi : Vᴴ * V * P = P) :
    Projection (V * P * Vᴴ) ∧ (V * P * Vᴴ).trace.re = P.trace.re ∧
    (V * P * Vᴴ).rank = P.rank ∧ V * P * Vᴴ * (V * Vᴴ) = V * P * Vᴴ := by
  have hs : P * (Vᴴ * V) = P := by
    simpa only [conjTranspose_mul,hp.herm,hv.herm] using congrArg conjTranspose hi
  have hy : Projection (V * P * Vᴴ) := by
    refine ⟨by rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
      hp.herm,Matrix.mul_assoc],?_⟩
    rw [Matrix.mul_assoc (V*P) Vᴴ,← Matrix.mul_assoc Vᴴ,← Matrix.mul_assoc Vᴴ,
      hi,← Matrix.mul_assoc,Matrix.mul_assoc V P P,hp.square]
  have ht : (V * P * Vᴴ).trace.re=P.trace.re := by
    rw [trace_mul_comm,← Matrix.mul_assoc,hi]
  have hr : (V * P * Vᴴ).rank=P.rank := by
    rw [hy.trace_rank,hp.trace_rank] at ht
    exact_mod_cast ht
  refine ⟨hy,ht,hr,?_⟩
  rw [Matrix.mul_assoc (V*P) Vᴴ,← Matrix.mul_assoc Vᴴ,← Matrix.mul_assoc,
    Matrix.mul_assoc V P,hs]

theorem push_movement (w u : unitaryGroup n ℂ) (hv : Projection (Vᴴ*V))
    (hp : Projection P) :
    ‖u.val * (V*P*Vᴴ)-(V*P*Vᴴ)*u.val‖^2 ≤
      2 * ‖w.val * P - P * w.val‖^2 + 8 * ‖u.val * V - V * w.val‖^2 := by
  let D := u.val * V - V * w.val
  let A := w.val * P - P * w.val
  have hv' : (1-Vᴴ*V).PosSemidef := (hv.sub Projection.one (Matrix.mul_one _)).pos
  have hvr : (1-(Vᴴ)ᴴ*Vᴴ).PosSemidef := by
    rw [conjTranspose_conjTranspose]
    exact flip_bound hv'
  have hp' : (1-Pᴴ*P).PosSemidef := by
    rw [hp.herm,hp.square]
    exact (hp.sub Projection.one (Matrix.mul_one _)).pos
  have h1 : w.val * Dᴴ * u.val = w.val*Vᴴ-Vᴴ*u.val := by
    unfold D
    rw [conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,Matrix.mul_sub,
      ← Matrix.mul_assoc w.val w.valᴴ,show w.val*w.valᴴ=1 from w.property.2,
      Matrix.one_mul,Matrix.sub_mul,Matrix.mul_assoc,Matrix.mul_assoc,
      show u.valᴴ*u.val=1 from u.property.1,Matrix.mul_one]
  have he : u.val * (V*P*Vᴴ)-(V*P*Vᴴ)*u.val =
      V*A*Vᴴ + (D*P*Vᴴ + V*(P*(w.val*Dᴴ*u.val))) := by
    rw [h1]
    unfold A D
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
    abel
  have h2 := (contract_right hvr (V*A)).trans (contract_left hv' A)
  have h3 := (contract_right hvr (D*P)).trans (contract_right hp' D)
  have h4 := (contract_left hv' (P*(w.val*Dᴴ*u.val))).trans
    (contract_left hp' (w.val*Dᴴ*u.val))
  rw [HS.right,HS.left,norm_star_m] at h4
  have h5 := (norm_add_le _ _).trans
    (add_le_add h2 ((norm_add_le _ _).trans (add_le_add h3 h4)))
  rw [he]
  change _ ≤ 2 * ‖A‖^2 + 8 * ‖D‖^2
  linarith only [pow_le_pow_left₀ (norm_nonneg _) h5 2,sq_nonneg (‖A‖-2*‖D‖)]

theorem push_boundary (w u : J → unitaryGroup n ℂ) (hv : Projection (Vᴴ*V))
    (hp : Projection P) :
    boundary u (V*P*Vᴴ) ≤ 2 * boundary w P + 8 * raw w u V := by
  rw [boundary_raw,boundary_raw,raw,raw,raw]
  simp only [← mul_div_assoc,← add_div,Finset.mul_sum,← sum_add_distrib]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (sum_le_sum fun j _ => push_movement (w j) (u j) hv hp)
    (Nat.cast_nonneg _)) (by norm_num)

/-- The raw error allowance for one block. -/
def blockError (w u : J → unitaryGroup n ℂ) (V B : Matrix n n ℂ) : ℝ :=
  4 * raw w u V + 2 * ((1-B) * (V*Vᴴ)).trace.re

theorem blockError_nonneg (w u : J → unitaryGroup n ℂ) (V : Matrix n n ℂ)
    (hb : Projection B) : 0 ≤ blockError w u V B := by
  have ht := tr_prod_pos (hb.sub Projection.one (Matrix.mul_one _)).pos
    (posSemidef_self_mul_conjTranspose V)
  unfold blockError raw
  positivity

/-- ALT (4.13) with the input expansion coefficient a, in raw trace units. -/
theorem half_rank_push (w u : J → unitaryGroup n ℂ) {a : ℝ} {r : ℕ}
    (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hb : Projection B) (hv : Projection (Vᴴ*V)) (hr : (Vᴴ*V).rank ≤ r)
    (hmin : ∀ X, Projection X → B*X=X → 2*X.rank ≤ r →
      a * X.trace.re ≤ boundary u X)
    (hp : Projection P) (hi : Vᴴ*V*P=P) (hk : 2*P.rank ≤ (Vᴴ*V).rank) :
    a/4 * P.trace.re ≤ boundary w P + blockError w u V B := by
  obtain ⟨hy,ht,hr',hs⟩ := push_projection hv hp hi
  have he := boundary_from_corner u ha ha' hb hy (hr'.symm ▸ hk.trans hr) hmin
  rw [ht] at he
  have hd := tr_prod_pos (hb.sub Projection.one (Matrix.mul_one _)).pos
    (hy.sub (range_proj hv) hs).pos
  rw [Matrix.mul_sub,trace_sub,Complex.sub_re] at hd
  have hn := tr_prod_pos (hb.sub Projection.one (Matrix.mul_one _)).pos hy.pos
  unfold blockError
  linarith only [he,hd,hn,push_boundary w u hv hp]

end LinearTest.Internal.Improvement

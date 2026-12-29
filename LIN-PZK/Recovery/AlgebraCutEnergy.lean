import Recovery.AlgebraClipBound
import Recovery.AlgebraContraction
import Recovery.AlgebraIsometry

/-! # Intertwining energy of a singular-value cutoff -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset
open scoped Matrix ComplexOrder BigOperators
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace

variable {m n J : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [Fintype J] [Nonempty J] {F C Y : Matrix n m ℂ} {P : Matrix m m ℂ} {a : ℝ}

def raw (u : J → unitaryGroup m ℂ) (v : J → unitaryGroup n ℂ) (X : Matrix n m ℂ) :=
  (∑ j, ‖(v j).val*X-X*(u j).val‖^2) / Fintype.card J / 4

theorem defect_raw (u : J → unitaryGroup m ℂ) (v : J → unitaryGroup n ℂ)
    (X : Matrix n m ℂ) :
    defect u v X = raw u v X / Fintype.card m := by
  rw [raw,defect]
  ring

theorem boundary_raw (u : J → unitaryGroup m ℂ) (P : Matrix m m ℂ) :
    boundary u P = raw u u P := by
  rw [boundary,lazy_energy_matrix,expect_eq_sum_div_card,card_univ,raw]

theorem clipped_raw (u : J → unitaryGroup m ℂ) (v : J → unitaryGroup n ℂ)
    (hc : Clipped F C) : raw u v C ≤ raw u v F :=
  div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (sum_le_sum fun j _ => hc.intertwine (v j) (u j)) (Nat.cast_nonneg _)) (by norm_num)

theorem gram_raw (u : J → unitaryGroup m ℂ) (v : J → unitaryGroup n ℂ)
    (hc : Clipped F C) : boundary u (Cᴴ*C) ≤ 4 * raw u v F := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (clipped_raw u v hc) (by norm_num : (0:ℝ) ≤ 4))
  rw [boundary_raw,raw,raw,← mul_div_assoc,← mul_div_assoc,Finset.mul_sum]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (sum_le_sum fun j _ => gram_movement hc.le_one (u j) (v j))
    (Nat.cast_nonneg _)) (by norm_num)

theorem scaled_movement (u : unitaryGroup m ℂ) (v : unitaryGroup n ℂ)
    (hc : Clipped F C) (hp : Projection P)
    (hy : Stretch (a⁻¹ • (C*P)) Y) (ha : 0 < a) :
    a^2 * ‖v.val*Y-Y*u.val‖^2 ≤
      2 * ‖v.val*F-F*u.val‖^2 + 2 * ‖u.val*P-P*u.val‖^2 := by
  have ht := hy.intertwine v u
  rw [Matrix.mul_smul,Matrix.smul_mul,← smul_sub,norm_smul,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),mul_pow,inv_pow] at ht
  have h := mul_le_mul_of_nonneg_left ht (sq_nonneg a)
  rw [← mul_assoc,mul_inv_cancel₀ (by positivity : a^2 ≠ 0),one_mul] at h
  exact (h.trans (restrict_movement hc.le_one hp u v)).trans
    (add_le_add (mul_le_mul_of_nonneg_left (hc.intertwine v u) (by norm_num)) le_rfl)

theorem restrict_raw (u : J → unitaryGroup m ℂ) (v : J → unitaryGroup n ℂ)
    (hc : Clipped F C) (hp : Projection P)
    (hy : Stretch (a⁻¹ • (C*P)) Y) (ha : 0 < a) :
    a^2 * raw u v Y ≤ 2 * raw u v F + 2 * boundary u P := by
  rw [boundary_raw,raw,raw,raw]
  simp only [← mul_div_assoc,← add_div,Finset.mul_sum,← sum_add_distrib]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (sum_le_sum fun j _ => scaled_movement (u j) (v j) hc hp hy ha)
    (Nat.cast_nonneg _)) (by norm_num)

end LinearTest.Internal.Improvement

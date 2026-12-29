import Recovery.AlgebraIntertwine

/-! # Intertwining defect after exact block-diagonal range correction

Alekseev–Liu–Thom Lemma 3.4. The trace normalization is by the dimension
of the domain, also for the rectangular target matrices.
-/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset
open scoped Matrix
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {I J n m : Type} [Fintype I] [Fintype J]
  [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

def defect (u : J → unitaryGroup m ℂ) (v : J → unitaryGroup n ℂ) (Y : Matrix n m ℂ) : ℝ :=
  (∑ j, ‖(v j).val*Y-Y*(u j).val‖^2) / (4 * Fintype.card J * Fintype.card m : ℝ)

theorem defect_nonneg (u : J → unitaryGroup m ℂ) (v : J → unitaryGroup n ℂ)
    (Y : Matrix n m ℂ) : 0 ≤ defect u v Y :=
  div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

private theorem defect_bound (u : J → unitaryGroup m ℂ) (v : J → unitaryGroup n ℂ)
    (hsize : Fintype.card n ≤ 3 * Fintype.card m) {b : ℕ} {Y Z : Matrix n m ℂ}
    (h : ∀ j, 3 * ((b:ℝ)+1) * (‖(v j).val*Z-Z*(u j).val‖^2 -
        2*4^b * ‖(v j).val*Y-Y*(u j).val‖^2) ≤ 224 * Fintype.card n) :
    3 * ((b:ℝ)+1) * (defect u v Z - 2*4^b * defect u v Y) ≤ 168 := by
  let d : ℝ := 4 * Fintype.card J * Fintype.card m
  have hs := sum_le_sum (s:=univ) fun j _ => h j
  rw [← Finset.mul_sum,sum_sub_distrib,← Finset.mul_sum,
    sum_const,card_univ,nsmul_eq_mul] at hs
  unfold defect
  rw [← mul_div_assoc,← sub_div,← mul_div_assoc]
  rcases (show 0 ≤ d by unfold d;positivity).eq_or_lt with h0|hpos
  · unfold d at h0
    rw [← h0,div_zero]
    norm_num
  apply (div_le_iff₀ hpos).mpr
  have hn : (Fintype.card n : ℝ) ≤ 3 * Fintype.card m := by exact_mod_cast hsize
  unfold d
  linarith only [hs,mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α:=ℝ) (Fintype.card J))]

private theorem exp_power (t : ℝ) (ht : 1 ≤ t) :
    (4:ℝ)^⌊2*t⌋₊ ≤ Real.exp (4*t) := by
  have he : (4:ℝ) ≤ Real.exp 2 := by
    have h : 2 ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
    rw [show (2 : ℝ) = 1 + 1 by norm_num,Real.exp_add]
    nlinarith only [h]
  refine (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) he _).trans ?_
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  linarith only [Nat.floor_le (show 0 ≤ 2*t by linarith only [ht])]

theorem edit_isometry (u : J → unitaryGroup m ℂ) (v : J → unitaryGroup n ℂ)
    (hsize : Fintype.card n ≤ 3 * Fintype.card m)
    (E : I → Matrix n n ℂ) (he : ∀ i, Projection (E i))
    (ho : ∀ i j, i ≠ j → E i * E j = 0) (hu : ∑ i, E i = 1)
    (hv : ∀ j i, Commute (v j).val (E i))
    (Y : Matrix n m ℂ) (hy : Projection (Yᴴ*Y)) (t : ℝ) (ht : 1 ≤ t) :
    ∃ Z : Matrix n m ℂ, Zᴴ*Z=Yᴴ*Y ∧ (∀ i, Commute (Z*Zᴴ) (E i)) ∧
      defect u v Z ≤ 2 * Real.exp (4*t) * defect u v Y + 32 / Real.sqrt t := by
  classical
  let b := ⌊2*t⌋₊
  obtain ⟨Z,h1,h2,h3⟩ := reweight E he ho hu hy b
  refine ⟨Z,h1,h2,?_⟩
  have h := defect_bound u v hsize (b:=b) (Y:=Y) (Z:=Z) fun j => h3 (u j) (v j) (hv j)
  have hb : 2*t ≤ (b:ℝ)+1 := (Nat.lt_floor_add_one _).le
  have ht' := zero_lt_one.trans_le ht
  have hr : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht'
  have hl : Real.sqrt t ≤ t := by nlinarith only [Real.sq_sqrt ht'.le,ht,hr]
  have hf : 168 ≤ (3 * ((b:ℝ)+1)) * (32 / Real.sqrt t) := by
    rw [← mul_div_assoc,le_div_iff₀ hr]
    linarith only [hb,hr,hl]
  have hd := (mul_le_mul_iff_of_pos_left (by positivity : 0 < 3 * ((b:ℝ)+1))).mp
    (h.trans hf)
  have hp : (4:ℝ)^b ≤ Real.exp (4*t) := exp_power t ht
  linarith only [hd,mul_le_mul_of_nonneg_right hp (defect_nonneg u v Y)]

end LinearTest.Internal.Improvement

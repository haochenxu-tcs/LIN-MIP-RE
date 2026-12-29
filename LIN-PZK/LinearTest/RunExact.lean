import LinearTest.RunAt

/-! # Exact tests on the real grid imply the integer predicates -/
noncomputable section
namespace LinearTest.Run
open Coefficient (Near delta)
open Finset Probe
open scoped BigOperators Classical

theorem closest {x : ℝ} {k j : ℤ} (hk : |x - k| < 1/2) (hj : Carry.Rounded x j) :
    k = j := by
  have he : |((k-j : ℤ) : ℝ)| < 1 := by
    rw [Int.cast_sub,abs_lt]
    obtain ⟨h₁,h₂⟩ := abs_lt.mp hk
    obtain ⟨h₃,h₄⟩ := abs_le.mp hj
    constructor <;> linarith
  have hi : |k-j| < 1 := by exact_mod_cast he
  rw [abs_lt] at hi
  omega

theorem residue_small {ε : ℝ} {x : ℤ} (h : Near ε (real x)) (he : ε < 1/2) :
    |(residue x : ℝ)| / base ≤ ε := by
  obtain ⟨k,hk⟩ := h
  have ht := closest (hk.trans_lt he) (nearest x)
  rw [ht,← real_residue,real,abs_div,abs_of_pos base_pos] at hk
  exact hk

theorem approx_of {x : ℤ} (h : Near (10 * delta) (real x)) : approx x := by
  have hb := residue_small h (by norm_num [delta_eq,base])
  rw [delta_eq,← mul_div_assoc,mul_one,div_le_div_iff_of_pos_right base_pos] at hb
  exact decide_eq_true (by exact_mod_cast hb : |residue x| ≤ 10)

theorem twist_of {x : ℤ} (h : Near (50 * delta) (real x)) : twist x := by
  have hb := residue_small h (by norm_num [delta_eq,base])
  rw [delta_eq,← mul_div_assoc,mul_one,div_le_div_iff_of_pos_right base_pos] at hb
  exact decide_eq_true (by exact_mod_cast hb : |residue x| ≤ 50)

theorem angle_of {k x : ℤ} (hk : 2 < k) (h : Near (1/(k:ℝ)) (real x)) : angle k x := by
  have hp : 2 < (k:ℝ) := by exact_mod_cast hk
  have hb := residue_small h (one_div_lt_one_div_of_lt (by norm_num) hp)
  rw [div_le_div_iff₀ base_pos (by linarith),one_mul,mul_comm] at hb
  exact decide_eq_true (by exact_mod_cast hb : k * |residue x| ≤ base)

theorem pin_of {x : ℤ} (h : ((1024 * real x : ℝ) : Product.Phase) = 0) : pin x := by
  obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp h
  rw [zsmul_eq_mul,mul_one] at hk
  have he : Near 0 (real (1024*x)) := by
    refine ⟨k,?_⟩
    rw [real_mul,Int.cast_ofNat,hk,sub_self,abs_zero]
  have hb := residue_small he (by norm_num)
  rw [div_le_iff₀ base_pos,zero_mul,abs_nonpos_iff] at hb
  exact decide_eq_true (by exact_mod_cast hb : residue (1024*x) = 0)

theorem small_of {x : ℤ} (h : |real x| ≤ 1/220) : small x := by
  rw [real,abs_div,abs_of_pos base_pos,div_le_div_iff₀ base_pos (by norm_num),one_mul,mul_comm] at h
  exact decide_eq_true (by exact_mod_cast h : 220 * |x| ≤ base)

theorem unit_of {x : ℤ} (h : 1/1500 ≤ real x ∧ real x ≤ 1/700) : unit x := by
  rw [real,div_le_div_iff₀ (by norm_num) base_pos,div_le_div_iff₀ base_pos (by norm_num),
    one_mul,mul_comm (x:ℝ),mul_comm (x:ℝ)] at h
  exact decide_eq_true (by exact_mod_cast h : base ≤ 1500*x ∧ 700*x ≤ base)

variable {X Y Z : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
  [Fintype Z] [Nonempty Z]

theorem point_zero {f : X → ℝ} (h : (𝔼 x, f x) ≤ 0) (hf : ∀ x, 0 ≤ f x) (x : X) : f x ≤ 0 := by
  have he := (expect_eq_zero_iff_of_nonneg univ_nonempty (fun a _ => hf a)).mp
    (h.antisymm (expect_nonneg fun a _ => hf a))
  exact (he x (mem_univ _)).le

theorem bad_nn (P : Prop) : 0 ≤ bad P := by unfold bad;split <;> norm_num

theorem z1 {P : X → Prop} (h : (𝔼 x, bad (P x)) ≤ 0) (x : X) : P x := by
  have he := point_zero h (fun _ => bad_nn _) x
  by_contra hn
  norm_num [bad,hn] at he

theorem z2 {P : X → Y → Prop} (h : (𝔼 x, 𝔼 y, bad (P x y)) ≤ 0) (x : X) (y : Y) : P x y :=
  z1 (point_zero h (fun _ => expect_nonneg fun _ _ => bad_nn _) x) y

theorem z3 {P : X → Y → Z → Prop} (h : (𝔼 x, 𝔼 y, 𝔼 z, bad (P x y z)) ≤ 0)
    (x : X) (y : Y) (z : Z) : P x y z :=
  z2 (point_zero h (fun _ => expect_nonneg fun _ _ => expect_nonneg fun _ _ => bad_nn _) x) y z

end LinearTest.Run

import LinearTest.HonestGateLemmas

/-!
# The pointwise tests of an honest register in §B

The physical unit is an exact circular grid point. The remaining
roundings are checked by triangle inequalities with the actual mesh.
-/

noncomputable section
namespace LinearTest.HonestGate

open Coefficient (mesh delta bin probe Near bin_error OnGrid)
open Valuation Finset
open Product (Phase)
open Probe (bad)
open scoped BigOperators Classical

variable {M : ℕ} {w a b c : ℝ}

def SignedGrid (x : ℝ) : Prop := ∃ k : ℤ, |2*k| ≤ mesh ∧ x = (k : ℝ) / mesh

theorem signed_grid (hx : |w| ≤ 1/2) : SignedGrid (signedBin w) := by
  have hm : (0 : ℝ) < mesh := by norm_num [mesh]
  have hh : |(round (w * mesh) : ℝ)| ≤ (mesh : ℝ)/2 + 1/2 := by
    have he := abs_sub_round (w * mesh)
    have h := abs_add_le (w * (mesh : ℝ)) ((round (w * mesh) : ℝ) - w * mesh)
    rw [add_sub_cancel, abs_mul, abs_of_pos hm, abs_sub_comm] at h
    linarith only [h,he,mul_le_mul_of_nonneg_right hx hm.le]
  have hi : |(round (w * mesh) : ℝ)| < (562949953421313 : ℝ) := by
    norm_num [mesh] at hh ⊢
    linarith
  have hz : |round (w * mesh)| < 562949953421313 := by exact_mod_cast hi
  refine ⟨round (w * mesh),?_,rfl⟩
  rw [abs_mul]
  norm_num [mesh] at hz ⊢
  omega

theorem signed_range (hx : |w| ≤ 1/2) : |signedBin w| ≤ 1/2 := by
  obtain ⟨k,hk,he⟩ := signed_grid hx
  have hm : (0 : ℝ) < mesh := by norm_num [mesh]
  have hh : |(2 : ℝ) * k| ≤ (mesh : ℝ) := by exact_mod_cast hk
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at hh
  rw [he, abs_div, abs_of_pos hm, div_le_iff₀ hm]
  linarith

theorem small_range (hw : |w| ≤ 4/1024) : |signedBin w| ≤ 1 / 220 := by
  have he := signed_error w
  have h := abs_add_le (signedBin w - w) w
  rw [sub_add_cancel] at h
  norm_num [delta,mesh] at he
  linarith

theorem add_probe {k : ℤ} (he : a + b - c = (k : ℝ)) (t : ZMod M) :
    Near (10 * delta) (probe c t - probe a t - probe b t) := by
  have h (x : ℝ) : Near (delta / 2) (probe x t - (t.val : ℝ) * x) := bin_error _
  obtain ⟨i,hi⟩ := h a
  obtain ⟨j,hj⟩ := h b
  obtain ⟨l,hl⟩ := h c
  refine ⟨l - i - j - t.val * k, ?_⟩
  push_cast
  obtain ⟨a₁,a₂⟩ := abs_le.mp hi
  obtain ⟨b₁,b₂⟩ := abs_le.mp hj
  obtain ⟨c₁,c₂⟩ := abs_le.mp hl
  have hm := congrArg (fun y : ℝ => (t.val : ℝ) * y) he
  dsimp only at hm
  have hd : 0 < delta := by norm_num [delta, mesh]
  apply abs_le.mpr
  constructor <;> linarith

theorem power_unit (t : ZMod M) :
    ((1024 * probe (1/1024) t : ℝ) : Phase) = 0 := by
  let k : ℤ := (t.val : ℤ) * 1099511627776
  have he : (t.val : ℝ) * (1/1024) * mesh = (k : ℝ) := by
    norm_num [k, mesh]
    ring
  rw [probe, bin, he, round_intCast]
  apply (AddCircle.coe_eq_zero_iff (1:ℝ)).mpr
  refine ⟨(t.val : ℤ) - 1024 * (k / mesh), ?_⟩
  have hid : ((k % mesh : ℤ) : ℝ) + (mesh : ℝ) * ((k / mesh : ℤ) : ℝ) =
      (t.val : ℝ) * 1099511627776 := by exact_mod_cast Int.emod_add_ediv k mesh
  rw [zsmul_eq_mul, mul_one, Int.cast_sub, Int.cast_natCast, Int.cast_mul, Int.cast_ofNat]
  norm_num [mesh] at hid ⊢
  linarith only [hid]

variable [NeZero M]

theorem derivative_bin (hw : Frequency M w) (t : ZMod M) :
    Near (10*delta) (probe w (t+1) - probe w t - signedBin w) := by
  obtain ⟨k,hk⟩ := derivative hw t
  refine ⟨k, ?_⟩
  obtain ⟨a,b⟩ := abs_le.mp hk
  obtain ⟨c,d⟩ := abs_le.mp (signed_error w)
  apply abs_le.mpr
  constructor <;> linarith

theorem chartTest (hw : Frequency M w) :
    GateFit.ChartTest 0 (fun n => triple M (lift w n)) (fun n => signedBin (lift w n)) := by
  refine ⟨tripleTest (lift_frequency hw), ?_, fun n => signed_range (lift_abs w n)⟩
  have he (n t : ZMod M) := bad_zero (derivative_bin (lift_frequency hw n) t)
  simp only [triple, he, expect_const_zero, le_refl]

theorem wireTest (hw : Frequency M w) (hb : |w| ≤ 4/1024) :
    GateFit.WireTest 0 (wire M w) := by
  refine ⟨?_, ?_, small_range hb, chartTest hw, chartTest hw, chartTest hw, ?_, ?_⟩
  · have he (t v : ZMod M) := bad_zero (Coefficient.triple hw t v)
    simp only [wire, triple, he, expect_const_zero, le_refl]
  · have he (t : ZMod M) := bad_zero (derivative_bin hw t)
    simp only [wire, triple, he, expect_const_zero, le_refl]
  · have he (n m t : ZMod M) := bad_zero (add_probe (sum_exact hw n m) t)
    simp only [sumCarry, charts] at he
    simp only [wire, tables, triple, he, expect_const_zero, le_refl]
  · have he (n t : ZMod M) := bad_zero (add_probe (step_exact hw n) t)
    simp only [stepCarry, charts] at he
    simp only [wire, tables, triple, he, expect_const_zero, le_refl]

theorem unitTest (M : ℕ) [NeZero M] : GateFit.UnitTest 0 (wire M (1/1024)) := by
  obtain ⟨a,b⟩ := abs_le.mp (signed_error (1/1024))
  norm_num [delta,mesh] at a b
  refine ⟨?_,?_,?_⟩
  · change 1/1500 ≤ signedBin (1/1024)
    linarith
  · change signedBin (1/1024) ≤ 1/700
    linarith
  · have he (t : ZMod M) := bad_zero (power_unit t)
    simp only [wire, triple, he, expect_const_zero, le_refl]

end LinearTest.HonestGate

import LinearTest.DrawMatrix
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-! # Exact determinant and rejection probabilities for the external sampler

The reduction to the field of two elements is uniform by translation.
For an arbitrary real-valued payoff on the accepted matrices, the failed
draw has payoff zero. -/
noncomputable section
namespace LinearTest.Draw
open Matrix Finset
open scoped MatrixGroups Matrix BigOperators Classical

section
variable {A B : Type} [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B]

theorem mean_surjective (q : A →+ B) (hq : Function.Surjective q) (f : B → ℝ) :
    (𝔼 a, f (q a)) = 𝔼 b, f b := by
  have ht (b : B) : (𝔼 a, f (q a + b)) = 𝔼 a, f (q a) := by
    obtain ⟨c,rfl⟩ := hq b
    exact Fintype.expect_equiv (Equiv.addRight c) _ _ (fun a => by simp)
  have hu (a : A) : (𝔼 b, f (q a + b)) = 𝔼 b, f b :=
    Fintype.expect_equiv (Equiv.addLeft (q a)) _ _ (fun _ => rfl)
  calc
    _ = 𝔼 b, 𝔼 a, f (q a + b) := by simp only [ht,Fintype.expect_const]
    _ = _ := by rw [expect_comm]; simp only [hu,Fintype.expect_const]

end

section
variable {R : Type} [CommRing R] [Fintype R] [DecidableEq R]

def accept (A : Mat R) : ℝ := if IsUnit A.det then 1 else 0

theorem mean_accept (R : Type) [CommRing R] [Fintype R] [DecidableEq R] :
    (𝔼 A : Mat R, accept A) =
      (Fintype.card (Good R) : ℝ) / Fintype.card (Mat R) := by
  simp [accept,Good,Fintype.expect_eq_sum_div_card,← sum_filter,Fintype.card_subtype]

theorem mean_normalized (f : SL(3,R) → ℝ) :
    (𝔼 A : Good R, f (normalize A)) = 𝔼 B, f B := by
  calc
    _ = 𝔼 x : Rˣ × SL(3,R), f x.2 := Fintype.expect_equiv (split R) _ _ (fun _ => rfl)
    _ = _ := by rw [← univ_product_univ,expect_product];simp only [Fintype.expect_const]

theorem rejection (f : SL(3,R) → ℝ) :
    (𝔼 A : Mat R, (sample A).elim 0 f) = (𝔼 A : Mat R, accept A) * (𝔼 B, f B) := by
  rw [mean_accept, ← mean_normalized, Fintype.expect_eq_sum_div_card, div_mul_eq_mul_div,
    Fintype.card_mul_expect]
  congr 1
  rw [← Fintype.sum_subtype_add_sum_subtype (fun A : Mat R => IsUnit A.det)]
  have he (A : {A : Mat R // ¬ IsUnit A.det}) : (sample A.val).elim 0 f = 0 := by
    rw [sample,dif_neg A.property];rfl
  simp only [he,sum_const_zero,add_zero]
  exact sum_congr rfl (fun A _ => by rw [sample_good];rfl)

end

theorem mod_two : (𝔼 A : Mat (ZMod 2), accept A) = 21 / 64 := by
  rw [mean_accept,binary_count,binary_total]
  norm_num

abbrev Residue (m : ℕ) := ZMod (2^m)
abbrev GroupAt (m : ℕ) := SL(3,Residue m)

variable {m : ℕ} (hm : 0 < m)

def reduce (hm : 0 < m) : Residue m →+* ZMod 2 :=
  ZMod.castHom (dvd_pow_self _ hm.ne') _

theorem unit_mod_two (x : Residue m) : IsUnit x ↔ IsUnit (reduce hm x) := by
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, (n : Residue m) = x := ⟨x.val,ZMod.natCast_zmod_val x⟩
  rw [map_natCast,ZMod.isUnit_iff_coprime,ZMod.isUnit_iff_coprime,Nat.coprime_pow_right_iff hm]

def redMatrix (hm : 0 < m) : Mat (Residue m) →+* Mat (ZMod 2) :=
  (reduce hm).mapMatrix

theorem redMatrix_surj : Function.Surjective (redMatrix hm) := by
  intro A
  refine ⟨Matrix.of fun i j => ((A i j).val : Residue m),?_⟩
  ext i j
  change reduce hm ((A i j).val : Residue m) = A i j
  rw [map_natCast,ZMod.natCast_zmod_val]

theorem accept_reduce (A : Mat (Residue m)) : accept A = accept (redMatrix hm A) := by
  have h : IsUnit A.det ↔ IsUnit (redMatrix hm A).det := by
    unfold redMatrix
    rw [← RingHom.map_det,unit_mod_two hm]
  simp only [accept,h]

include hm in
theorem fraction : (𝔼 A : Mat (Residue m), accept A) = 21 / 64 := by
  simp only [accept_reduce hm]
  exact (mean_surjective (redMatrix hm).toAddMonoidHom (redMatrix_surj hm) accept).trans mod_two

include hm in
theorem matrix_law (f : GroupAt m → ℝ) :
    (𝔼 A : Mat (Residue m), (sample A).elim 0 f) = 21 / 64 * (𝔼 B, f B) := by
  rw [rejection,fraction hm]

end LinearTest.Draw

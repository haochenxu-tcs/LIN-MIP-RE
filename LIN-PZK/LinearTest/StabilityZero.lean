import LinearTest.StabilityEstimate

/-! # Zero multiplicative defect needs no extension (P (A1)) -/
namespace LinearTest.Stability
open Finset
open scoped BigOperators

variable {F X : Type} [Group F] [Fintype F] [Fintype X] (V : F → Equiv.Perm X)

theorem defect_nn (h : F) : 0 ≤ defect V h :=
  expect_nonneg fun _ _ => expect_nonneg fun _ _ => fail_nonneg _ _

theorem zero_iff : eps V = 0 ↔ ∃ W : F →* Equiv.Perm X, ∀ h, W h = V h := by
  constructor
  · intro hε
    have hd (h : F) : defect V h = 0 :=
      (expect_eq_zero_iff_of_nonneg univ_nonempty (fun g _ => defect_nn V g)).mp hε h (mem_univ h)
    have hm (a b : F) : V (a*b) = V a * V b := by
      apply Equiv.ext
      intro x
      letI : Nonempty X := ⟨x⟩
      let f := fun (g : F) (z : X) => fail (V (g*b) z) (V g (V b z))
      have hx : (𝔼 z, f a z) = 0 :=
        (expect_eq_zero_iff_of_nonneg (f := fun g => 𝔼 z, f g z) univ_nonempty
          (fun _ _ => expect_nonneg fun _ _ => fail_nonneg _ _)).mp (hd b) a (mem_univ a)
      have he : f a x = 0 :=
        (expect_eq_zero_iff_of_nonneg (f := f a) univ_nonempty
          (fun _ _ => fail_nonneg _ _)).mp hx x (mem_univ x)
      by_contra h
      exact one_ne_zero ((fail_ne h).symm.trans he)
    have ho : V 1 = 1 := mul_left_cancel (calc
      V 1 * V 1 = V (1*1) := (hm 1 1).symm
      _ = V 1 * 1 := by rw [one_mul,mul_one])
    exact ⟨{toFun := V, map_one' := ho, map_mul' := hm},fun _ => rfl⟩
  · rintro ⟨W,hw⟩
    simp [eps,defect,← hw,map_mul,Equiv.Perm.mul_apply,fail_self]

end LinearTest.Stability

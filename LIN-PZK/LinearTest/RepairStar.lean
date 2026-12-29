import LinearTest.StarCore
import LinearTest.RepairPotential

/-!
# Affine panel distance and full-view loss for P Lemma 4.1

A nonconstant affine map has exact rejection probability 1/p for
the test that its value is nonzero. This is proved by averaging
translations in any direction of nonzero derivative. No dimension
restriction on the panel is necessary.
-/
noncomputable section
namespace LinearTest.Star
open Finset Repair
open scoped Classical BigOperators

variable {p : ℕ} [Fact p.Prime] {U : Type} [AddCommGroup U] [Fintype U]

omit [Fact p.Prime] in
theorem nz_ind (x : ZMod p) : nz x = ind (x ≠ 0) := by
  by_cases h : x = 0 <;> simp [nz,ind,h]

theorem affine_distance (f : U → ZMod p)
    (ha : ∀ a b, f (a+b) - f a - f b + f 0 = 0)
    (hn : ∃ a, f a ≠ 0) : 1 - 1 / (p:ℝ) ≤ cost f := by
  let d : U →+ ZMod p := {
    toFun := fun x => f x - f 0
    map_zero' := sub_self _
    map_add' := by
      intro x y
      linear_combination ha x y }
  by_cases h : ∀ b, d b = 0
  · obtain ⟨a,ha'⟩ := hn
    have hf (b : U) : nz (f b) = 1 := by
      have hb : f b = f a := (sub_eq_zero.mp (h b)).trans (sub_eq_zero.mp (h a)).symm
      simp [nz,hb,ha']
    simp only [cost,hf,Fintype.expect_const]
    exact sub_le_self _ (by positivity)
  push_neg at h
  obtain ⟨b,hb⟩ := h
  have hv (a : U) (t : ZMod p) : f (a + t.val • b) = f a + t * d b := by
    have hd := d.map_add a (t.val • b)
    rw [map_nsmul,nsmul_eq_mul,ZMod.natCast_zmod_val] at hd
    change f _ - f 0 = (f a - f 0) + _ at hd
    linear_combination hd
  have hz (a : U) (t : ZMod p) : nz (f (a + t.val • b)) =
      1 - (if t = -f a / d b then (1:ℝ) else 0) := by
    have ht : f (a + t.val • b) = 0 ↔ t = -f a / d b := by
      rw [hv,eq_div_iff hb,add_comm,← eq_neg_iff_add_eq_zero]
    simp only [nz,ht]
    split <;> norm_num
  have hs (a : U) : (𝔼 t : ZMod p, nz (f (a + t.val • b))) = 1 - 1 / (p:ℝ) := by
    simp only [hz,expect_sub_distrib,Fintype.expect_const]
    rw [Fintype.expect_eq_sum_div_card]
    simp [ZMod.card]
  have ht (t : ZMod p) : (𝔼 a, nz (f (a + t.val • b))) = cost f :=
    Fintype.expect_equiv (Equiv.addRight _) _ _ fun _ => rfl
  have he := expect_comm univ univ (fun (a : U) (t : ZMod p) => nz (f (a + t.val • b)))
  simp only [hs,ht,Fintype.expect_const] at he
  exact he.le

variable {Ω : Type} [Fintype Ω]

theorem affine_panel (τ : U → Ω → Ω) (ht : ∀ a, Function.Bijective (τ a)) (f : Ω → ZMod p)
    (hf : ∀ x a b, f (τ (a+b) x) - f (τ a x) - f (τ b x) + f (τ 0 x) = 0) :
    (𝔼 x, ind (∃ a, f (τ a x) ≠ 0)) ≤ 2 * cost f := by
  have hp : 2 ≤ (p:ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).two_le
  have h (x : Ω) : ind (∃ a, f (τ a x) ≠ 0) ≤ 2 * (𝔼 a, nz (f (τ a x))) := by
    unfold ind
    split
    · rename_i hn
      have hh : 1 / (p:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hp
      have hd := affine_distance (fun a => f (τ a x)) (hf x) hn
      unfold cost at hd
      linarith
    · apply mul_nonneg (by norm_num)
      exact expect_nonneg fun _ _ => by rw [nz_ind];exact (ind_mem _).1
  have hh := expect_le_expect (s := univ) fun x _ => h x
  have he (a : U) : (𝔼 x, nz (f (τ a x))) = cost f :=
    Fintype.expect_bijective (τ a) (ht a) _ _ (fun _ => rfl)
  rw [← mul_expect,expect_comm] at hh
  simpa only [he,Fintype.expect_const] using hh

variable {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
variable {X Y : W V p → ZMod p}

omit [Module (ZMod p) V] [Fintype V] in
theorem row_affine (hX : Row X) (x : W V p) (a b : V) :
    X (row (a+b) x) - X (row a x) - X (row b x) + X (row 0 x) = 0 := by
  have h := hX a b x
  simp only [row,add_assoc,add_comm b a,add_zero,Prod.mk.eta] at h ⊢
  exact h

omit [Fintype V] in
theorem line_affine (hX : Line X) (x : W V p) (a b : ZMod p) :
    X (line (a+b) x) - X (line a x) - X (line b x) + X (line 0 x) = 0 := by
  have h := hX a b x
  simp only [line,add_assoc,add_comm b a,add_zero,zero_smul,add_smul,
    add_comm (b • x.1) (a • x.1),Prod.mk.eta] at h ⊢
  exact h

omit [Module (ZMod p) V] in
theorem row_panel (hX : Row X) (hY : Row Y) :
    (𝔼 x, ind (∃ a, X (row a x) ≠ Y (row a x))) ≤ 2 * cost (X-Y) := by
  have ht (a : V) : Function.Bijective (row a : W V p → W V p) := by
    exact Function.bijective_iff_has_inverse.mpr ⟨row (-a),by intro x;simp [row],by intro x;simp [row]⟩
  have hxy : Row (X-Y) := by
    intro a b x
    simp only [Pi.sub_apply]
    linear_combination hX a b x - hY a b x
  simpa only [Pi.sub_apply,sub_ne_zero] using affine_panel row ht (X-Y) (row_affine hxy)

theorem line_panel (hX : Line X) (hY : Line Y) :
    (𝔼 x, ind (∃ a, X (line a x) ≠ Y (line a x))) ≤ 2 * cost (X-Y) := by
  have ht (a : ZMod p) : Function.Bijective (line a : W V p → W V p) := by
    exact Function.bijective_iff_has_inverse.mpr ⟨line (-a),
      by intro x;simp [line,neg_smul],by intro x;simp [line,neg_smul]⟩
  have hxy : Line (X-Y) := by
    intro a b x
    simp only [Pi.sub_apply]
    linear_combination hX a b x - hY a b x
  simpa only [Pi.sub_apply,sub_ne_zero] using affine_panel line ht (X-Y) (line_affine hxy)

end LinearTest.Star

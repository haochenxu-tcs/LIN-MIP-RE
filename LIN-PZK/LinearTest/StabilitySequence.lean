import LinearTest.Stability
import LinearTest.StabilityZero
import LinearTest.StabilityRate

/-!
# Uniform correction along varying finite permutation actions (P (A1))

For a prescribed vanishing error allowance the same extension works
simultaneously for every law meeting that allowance. If every column
has small defect this gives one uniform error bound for all elements.
-/
noncomputable section
namespace LinearTest.Stability
open Filter Finset
open scoped Topology BigOperators Classical

variable {F X : ℕ → Type} [∀ i, Group (F i)] [∀ i, Fintype (F i)]
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (V : ∀ i, F i → Equiv.Perm (X i)) (a : ℕ → ℝ)

theorem sequence (h : ∀ i, eps (V i) ≤ a i) (ha : Tendsto a atTop (𝓝 0)) :
    ∃ (Y : ℕ → Type) (_ : ∀ i, Fintype (Y i)) (e : ∀ i, X i ↪ Y i)
      (W : ∀ i, F i →* Equiv.Perm (Y i)) (b : ℕ → ℝ),
      Tendsto (fun i => (Fintype.card (Y i) : ℝ) / Fintype.card (X i)) atTop (𝓝 1) ∧
      Tendsto b atTop (𝓝 0) ∧
      ∀ i (ν : F i → ℝ), (∀ g, 0 ≤ ν g) → ∑ g, ν g = 1 →
        (∑ g, ν g * defect (V i) g) ≤ a i →
        (∑ g, ν g * (𝔼 x, fail (W i g (e i x)) (e i (V i g x)))) ≤ b i := by
  let t := fun i => radius (a i) i
  have hp (i) : 0 < t i := radius_pos _ _
  have h0 (i) : 0 ≤ a i := (eps_nonnegative (V i)).trans (h i)
  choose Y inst e W hlow hhigh herr using
    fun i => finite (V i) (t i) (hp i) (radius_lt _ _)
  have ht : Tendsto t atTop (𝓝 0) := radius_limit ha
  have hc : Tendsto (fun i => a i / t i ^ 2) atTop (𝓝 0) := radius_cost h0 ha
  refine ⟨Y,inst,e,W,fun i => 3*(a i / t i^2),?_,?_,?_⟩
  · have hlim := ((ht.const_sub 1).inv₀ (by norm_num)).add hc
    simp only [sub_zero,inv_one,add_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim hlow ?_
    intro i
    exact (hhigh i).trans (add_le_add_left
      (div_le_div_of_nonneg_right (h i) (sq_nonneg _)) _)
  · simpa only [mul_zero] using hc.const_mul 3
  · intro i ν hν hs hm
    apply (herr i ν hν hs).trans
    have he := div_le_div_of_nonneg_right (h i) (sq_nonneg (t i))
    have hl : (∑ g, ν g * defect (V i) g) / t i ≤ a i / t i ^ 2 :=
      (div_le_div_of_nonneg_right hm (hp i).le).trans (radius_linear (h0 i) i)
    rw [mul_div_assoc]
    linarith only [he,hl]

theorem uniform_sequence (h : ∀ i g, defect (V i) g ≤ a i) (ha : Tendsto a atTop (𝓝 0)) :
    ∃ (Y : ℕ → Type) (_ : ∀ i, Fintype (Y i)) (e : ∀ i, X i ↪ Y i)
      (W : ∀ i, F i →* Equiv.Perm (Y i)) (b : ℕ → ℝ),
      Tendsto (fun i => (Fintype.card (Y i) : ℝ) / Fintype.card (X i)) atTop (𝓝 1) ∧
      Tendsto b atTop (𝓝 0) ∧
      ∀ i g, (𝔼 x, fail (W i g (e i x)) (e i (V i g x))) ≤ b i := by
  have he (i) : eps (V i) ≤ a i := expect_le univ_nonempty (fun g _ => h i g)
  obtain ⟨Y,inst,e,W,b,hY,hb,hw⟩ := sequence V a he ha
  refine ⟨Y,inst,e,W,b,hY,hb,fun i g => ?_⟩
  have ht := hw i (fun k => if k = g then 1 else 0)
    (fun k => by dsimp only; split <;> norm_num) (by simp)
    (by simpa [ite_mul] using h i g)
  simpa [ite_mul] using ht

end LinearTest.Stability

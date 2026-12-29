import Advance.ExpandReturn
import Advance.ExpandFull

/-! # The repaired free expanding core with asymptotic comparison of both
the labels and all original marked arrows, on a common ambient set -/
noncomputable section
namespace LinearTest.Expand
open Filter Hamming ExpanderMass Decomp Equiv Finset Core
open scoped Classical Topology BigOperators

section
variable {X Y : Type} [Fintype X]

theorem return_cost (e : X ↪ Y) (s : Perm X) (t : Perm Y)
    (R : Set Y) (τ : Perm R) (ht : ∀ x : R, t x.val ∈ R → (τ x).val = t x.val) :
    density {x | ¬∃ hx : e x ∈ R, (τ ⟨e x,hx⟩).val = e (s x)} ≤
      cost e s t + (density (e ⁻¹' Rᶜ) + density (e ⁻¹' Rᶜ)) := by
  have he := pull_perm s (e ⁻¹' Rᶜ)
  refine (density_union_bound ?_).trans (add_le_add le_rfl
    ((density_union_bound (Set.Subset.rfl (s:=e ⁻¹' Rᶜ ∪ s ⁻¹' (e ⁻¹' Rᶜ)))).trans_eq
      (congrArg (_ + ·) he)))
  intro x hx
  by_contra hn
  have hh : t (e x) = e (s x) := not_not.mp (fun h => hn (Or.inl h))
  have hy : e x ∈ R := not_not.mp (fun h => hn (Or.inr (Or.inl h)))
  have hz : e (s x) ∈ R := not_not.mp (fun h => hn (Or.inr (Or.inr h)))
  exact hx ⟨hy,(ht ⟨e x,hy⟩ (by rw [hh]; exact hz)).trans hh⟩

theorem label_cost (e : X ↪ Y) (s : Perm X) (t : Perm Y)
    (R : Set Y) (τ : R → R) (ht : ∀ x : R, (τ x).val = t x.val) :
    density {x | ¬∃ hx : e x ∈ R, (τ ⟨e x,hx⟩).val = e (s x)} ≤
      (𝔼 x, Stability.fail (t (e x)) (e (s x))) + density (e ⁻¹' Rᶜ) := by
  rw [← Stabilizer.density_fail]
  apply density_union_bound
  intro x hx
  apply or_iff_not_imp_right.mpr
  intro hy he
  exact hx ⟨not_not.mp hy,(ht _).trans he.symm⟩

end

variable {J I : Type} [Fintype I] {X : ℕ → Type} [∀ i, Fintype (X i)]
    [∀ i, Nonempty (X i)] {δ : ℕ → ℝ} {σ : ∀ i, I → Perm (X i)}
    (M : ∀ i, Marks J I (X i) (σ i) (δ i))

set_option maxHeartbeats 1000000 in
theorem ready {h : ℝ} (hh : 0 < h) (he : ∀ i, Expands (σ i) h)
    (hδ : Tendsto δ atTop (𝓝 0)) : ∃ k : ℕ, Nonempty (Ready M h k) := by
  obtain ⟨D⟩ := repair_all M hh he hδ
  haveI : ∀ n, Nonempty (D.Y n) := fun n => Nonempty.map (D.e n) inferInstance
  let r := fun i => ratio (X i) (D.Y i)
  let c := fun i => ∑ j, cost (D.e i) (σ i j) (D.arrows i j)
  let ε := fun i => (c i + h*(r i-1)) / r i
  have hr : Tendsto r atTop (𝓝 1) := D.ratio
  have hc : Tendsto c atTop (𝓝 0) := D.price
  have hε : Tendsto ε atTop (𝓝 0) := by
    simpa only [sub_self,mul_zero,add_zero,zero_div] using
      (hc.add ((hr.sub_const 1).const_mul h)).div hr one_ne_zero
  have hb : Tendsto (fun i => density (locus (D.W i))ᶜ) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => density_nonneg _) (fun i =>
      old_to_new (D.e i) (locus (D.W i))ᶜ) ?_
    simpa only [sub_self,add_zero] using D.bad.add (hr.sub_const 1)
  have ht : Tendsto (fun i => 4*ε i/h) atTop (𝓝 0) := by simpa using (hε.const_mul 4).div_const h
  obtain ⟨k,hk⟩ := eventually_atTop.mp
    ((ht.eventually_lt_const (by norm_num : (0:ℝ)<1/6)).and
      (hb.eventually_lt_const (by norm_num : (0:ℝ)<2/3)))
  have hk' (n : ℕ) := hk (n+k) (Nat.le_add_left k n)
  choose R P τ hR hd hP hcomm hex hτ using fun n => finite_return
    (D.W (n+k)) (D.arrows (n+k)) (D.exact_comm (n+k)) hh
    (expansion (D.e (n+k)) (σ (n+k)) (D.arrows (n+k)) hh (he (n+k)))
    (hk' n).1.le (hk' n).2.le
  have hf : Tendsto (fun n => n+k) atTop atTop := tendsto_add_atTop_nat k
  have hmiss : Tendsto (fun n => density (R n)ᶜ) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => density_nonneg _) (fun n => ?_) (ht.comp hf)
    rw [density_compl]
    exact hd n
  have hcover : Tendsto (fun n => density (R n)) atTop (𝓝 1) := by
    have hp := hmiss.const_sub 1
    rw [sub_zero] at hp
    exact hp.congr' (Eventually.of_forall fun n =>
      (show 1-density (R n)ᶜ = density (R n) by rw [density_compl,sub_sub_cancel]))
  have hhmiss : Tendsto (fun n => density (D.e (n+k) ⁻¹' (R n)ᶜ)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => density_nonneg _) (fun n => old_upper (D.e (n+k)) (R n)ᶜ)
      (by simpa only [mul_zero] using (hr.comp hf).mul hmiss)
  refine ⟨k,⟨⟨fun n => D.Y (n+k),fun n => D.fin (n+k),fun n => D.e (n+k),
    R,hR,P,τ,hcomm,hex,hr.comp hf,hcover,?_,?_⟩⟩⟩
  · intro j
    have hj (i) : cost (D.e i) (σ i j) (D.arrows i j) ≤ c i :=
      single_le_sum (f:=fun j => cost (D.e i) (σ i j) (D.arrows i j))
        (fun _ _ => density_nonneg _) (mem_univ _)
    refine squeeze_zero (fun _ => density_nonneg _) (fun n =>
      (return_cost (D.e (n+k)) (σ (n+k) j) (D.arrows (n+k) j) (R n) (τ n j) (hτ n j)).trans
      (add_le_add (hj (n+k)) le_rfl)) ?_
    simpa only [add_zero] using (hc.comp hf).add (hhmiss.add hhmiss)
  · intro a
    refine squeeze_zero (fun _ => density_nonneg _) (fun n =>
      (label_cost (D.e (n+k)) ((M (n+k)).V (a n)) (D.W (n+k) (a n))
        (R n) ((P n).act (a n)) (hP n (a n))).trans
        (add_le_add (D.old _ _) le_rfl)) ?_
    simpa only [add_zero] using (D.bound.comp hf).add hhmiss

end LinearTest.Expand

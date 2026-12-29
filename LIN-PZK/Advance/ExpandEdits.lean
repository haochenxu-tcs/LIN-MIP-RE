import Advance.ExpandEquivariant

/-! # Quantitative cost on old vertices of the equivariant orbit repair -/
noncomputable section
namespace LinearTest.Expand
open Filter Hamming ExpanderMass Decomp Equiv Finset ChartsRecovery
open scoped Classical Topology BigOperators

section
variable {X Y A : Type} [Group A] [Fintype A] [Fintype X] [Fintype Y]
    (W : A →* Perm Y) (e : X ↪ Y)

def cost (s : Perm X) (t : Perm Y) := density {x | t (e x) ≠ e (s x)}

theorem repair_cost (V : A → Perm X) {b η : ℝ}
    (hb : ∀ a, (𝔼 x, Stability.fail (W a (e x)) (e (V a x))) ≤ b)
    (s : Perm X) (hc : ∀ a, d (V a * s) (s * V a) ≤ η) :
    ∃ t : Perm Y, (∀ a x, t (W a x) = W a (t x)) ∧
      cost e s t ≤ density {x | e x ∉ locus W} + 2*(2*b + η) := by
  let T := s.extendDomain (Equiv.ofInjective e e.injective)
  have hT (x : X) : T (e x) = e (s x) :=
    Perm.extendDomain_apply_image s (Equiv.ofInjective e e.injective) x
  obtain ⟨t,ht,he⟩ := repair_arrow W T
  have hne : density {x | ¬agrees W T (e x) (e (s x))} ≤ 2*Stabilizer.error W e s T := by
    rw [density,points,← sum_boole,Stabilizer.error,expect_comm,
      ← Fintype.expect_eq_sum_div_card,mul_expect]
    apply expect_le_expect
    intro x _
    split
    next h =>
      change ¬(𝔼 a, Stabilizer.loss W T (e x) (e (s x)) a) < 1/2 at h
      linarith
    · exact mul_nonneg (by norm_num) (expect_nonneg fun _ _ => Stability.fail_nonneg _ _)
  refine ⟨t,ht,(density_union_bound ?_).trans
    (add_le_add le_rfl (hne.trans (mul_le_mul_of_nonneg_left
      (Stabilizer.comm_transfer W e V hb s T hT hc) (by norm_num))))⟩
  intro x hx
  apply or_iff_not_imp_left.mpr
  intro h h'
  exact hx ((he _ (not_not.mp h) (by rw [hT]; exact h')).trans (hT x))

end

variable {J I : Type} [Fintype I] {X : ℕ → Type} [∀ i, Fintype (X i)]
    [∀ i, Nonempty (X i)] {δ : ℕ → ℝ} {σ : ∀ i, I → Perm (X i)}
    (M : ∀ i, Marks J I (X i) (σ i) (δ i))

structure Repair where
  Y : ℕ → Type
  fin : ∀ i, Fintype (Y i)
  e : ∀ i, X i ↪ Y i
  W : ∀ i, (M i).A →* Perm (Y i)
  b : ℕ → ℝ
  ratio : Tendsto (fun i => (Fintype.card (Y i) : ℝ) / Fintype.card (X i)) atTop (𝓝 1)
  bound : Tendsto b atTop (𝓝 0)
  old : ∀ i a, (𝔼 x, Stability.fail (W i a (e i x)) (e i ((M i).V a x))) ≤ b i
  bad : Tendsto (fun i => density {x | e i x ∉ locus (W i)}) atTop (𝓝 0)
  arrows : ∀ i, I → Perm (Y i)
  exact_comm : ∀ i j a x, arrows i j (W i a x) = W i a (arrows i j x)
  price : Tendsto (fun i => ∑ j, cost (e i) (σ i j) (arrows i j)) atTop (𝓝 0)

attribute [instance] Repair.fin

theorem repair_all {h : ℝ} (hh : 0 < h) (he : ∀ i, Expands (σ i) h)
    (hδ : Tendsto δ atTop (𝓝 0)) : Nonempty (Repair M) := by
  obtain ⟨Y,F,e,W,b,hY,hb,hw,hf⟩ := marks_repair M hh he hδ
  choose t ht hc using fun i j => repair_cost (W i) (e i) (M i).V (hw i)
    (σ i j) ((M i).commute j)
  refine ⟨⟨Y,F,e,W,b,hY,hb,hw,hf,t,ht,?_⟩⟩
  have hl (j) : Tendsto (fun i => cost (e i) (σ i j) (t i j)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => density_nonneg _) (fun i => hc i j)
      (by simpa using hf.add (((hb.const_mul 2).add hδ).const_mul 2))
  simpa only [sum_const_zero] using tendsto_finset_sum univ (fun j _ => hl j)

end LinearTest.Expand

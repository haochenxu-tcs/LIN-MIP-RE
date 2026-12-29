import LinearTest.ChartParts
import LinearTest.ChartBasis

/-! # Uniform partition estimates from edited arrows and centralizer defects -/
noncomputable section
namespace LinearTest.ChartsRecovery
open Finset Equiv ExpanderMass Decomp Hamming
open scoped Classical Matrix

variable {X S A : Type} [Fintype X] [Fintype S] [Nonempty X]
    {σ τ : S → Perm X} {h : ℝ} {K : Finset (Set X)}

omit [Nonempty X] in
theorem edit_sum (σ τ : S → Perm X) (K : Finset (Set X)) :
    ∑ j, d (σ j) (τ j) ≤ price σ K τ :=
  le_add_of_nonneg_left (density_nonneg _)

omit [Nonempty X] in
theorem edit_one (σ τ : S → Perm X) (K : Finset (Set X)) (j : S) :
    d (σ j) (τ j) ≤ price σ K τ :=
  (single_le_sum (f := fun i => d (σ i) (τ i)) (fun _ _ => invariant.nonneg _ _)
    (mem_univ j)).trans (edit_sum σ τ K)

omit [Nonempty X] in
theorem shifted_cuts (dec : Result σ h K τ) (V : Perm X) :
    Component.cuts σ (part K ∘ V) ≤ defect σ V + price σ K τ := by
  apply le_trans _ (add_le_add le_rfl (edit_sum σ τ K))
  unfold Component.cuts defect
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  calc
    _ ≤ d (V * σ j) (τ j * V) := by
      rw [← rate_d, ← rate_eq]
      exact rate_mono fun x hx =>
        (congrArg (part K) hx).trans (part_stable dec j (V x))
    _ ≤ _ := by
      simpa only [invariant.right] using invariant.triangle (V * σ j) (σ j * V) (τ j * V)

theorem part_motion (dec : Result σ h K τ) (hh : 0 < h) (V : Perm X) :
    ∃ F : Set X → Set X, rate (fun x => part K (V x) = F (part K x)) ≤
      (defect σ V + 2 * price σ K τ) / h := by
  obtain ⟨q,hq⟩ := modal dec hh (part K ∘ V)
  refine ⟨q,hq.trans (div_le_div_of_nonneg_right ?_ hh.le)⟩
  linarith only [shifted_cuts dec V]

omit [Nonempty X] in
theorem part_kernel (dec : Result σ h K τ) (V : Perm X) (j : S) :
    rate (fun x => part K (V x) = part K x) ≤ d V (σ j) + price σ K τ := by
  apply le_trans _ ((invariant.triangle V (σ j) (τ j)).trans
    (add_le_add le_rfl (edit_one σ τ K j)))
  rw [← rate_d]
  exact rate_mono fun x hx => (congrArg (part K) hx).trans (part_stable dec j x)

variable [AddCommGroup A] {r s : ℕ}

theorem control_rate (dec : Result σ h K τ) (hh : 0 < h) (u : A → Perm X)
    (ρ : (Fin r → ℤ) →+ A) (v : Matrix (Fin r) (Fin s) ℤ) (w : Matrix (Fin s) (Fin r) ℤ)
    {ε : ℝ} (he : price σ K τ ≤ ε) (hc : ∀ a, defect σ (u a) ≤ ε)
    (hk : ∀ j, rate (fun x => part K (u (ρ (kernelProj v w (axis j))) x) = part K x) ≤ 2*ε) :
    ∃ F : A → Set X → Set X,
      (∀ a, rate (fun x => part K (u a x) = F a (part K x)) ≤ 3*ε/h) ∧
      ∀ b ∈ basisLabels ρ v w, rate (fun x => part K (u b x) = part K x) ≤ 2*ε := by
  choose F hF using fun a => part_motion dec hh (u a)
  refine ⟨F,fun a => (hF a).trans (div_le_div_of_nonneg_right ?_ hh.le),?_⟩
  · linarith only [hc a,he]
  intro b hb
  obtain ⟨j,_,rfl⟩ := mem_image.mp hb
  exact hk j

theorem control (dec : Result σ h K τ) (hh : 0 < h) (u : A → Perm X)
    (ρ : (Fin r → ℤ) →+ A) (v : Matrix (Fin r) (Fin s) ℤ) (w : Matrix (Fin s) (Fin r) ℤ)
    {ε : ℝ} (he : price σ K τ ≤ ε) (hc : ∀ a, defect σ (u a) ≤ ε)
    (hk : ∀ j, ∃ k, d (u (ρ (kernelProj v w (axis j)))) (σ k) ≤ ε) :
    ∃ F : A → Set X → Set X,
      (∀ a, rate (fun x => part K (u a x) = F a (part K x)) ≤ 3*ε/h) ∧
      ∀ b ∈ basisLabels ρ v w, rate (fun x => part K (u b x) = part K x) ≤ 2*ε := by
  choose F hF using fun a => part_motion dec hh (u a)
  refine ⟨F,fun a => (hF a).trans (div_le_div_of_nonneg_right ?_ hh.le),?_⟩
  · linarith only [hc a,he]
  intro b hb
  obtain ⟨j,_,rfl⟩ := mem_image.mp hb
  obtain ⟨k,hk⟩ := hk j
  exact (part_kernel dec _ k).trans ((add_le_add hk he).trans_eq (two_mul _).symm)

end LinearTest.ChartsRecovery

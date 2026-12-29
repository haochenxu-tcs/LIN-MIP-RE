import LinearTest.DecompLocal

/-! # Extending the edits of the generators to each group element
A fixed element is represented by a fixed word of finite length. Closure
induction yields an approximation preserving the chosen partition, and
bi-invariance transports all pointwise multiplication relations.
-/
noncomputable section
namespace LinearTest.Decomp
open Hamming ExpanderMass Filter Equiv Finset
open scoped Classical Topology

variable {X : ℕ → Type} [∀ i, Fintype (X i)] {l : Filter ℕ}
    {Γ I : Type} [Group Γ] [Fintype I]
    {σ : ∀ i, Γ → Perm (X i)} {K : ∀ i, Finset (Set (X i))}
    {τ : ∀ i, I → Perm (X i)} {a : I → Γ} {h : ℝ}

def Near (l : Filter ℕ) (p q : ∀ i, Perm (X i)) :=
  Tendsto (fun i => d (p i) (q i)) l (𝓝 0)

variable {p q r s : ∀ i, Perm (X i)}

theorem Near.symm (hp : Near l p q) : Near l q p := by
  simpa only [Near,invariant.symm (p _) (q _)] using hp

theorem Near.trans (hp : Near l p q) (hq : Near l q r) : Near l p r := by
  unfold Near at *
  exact squeeze_zero (fun _ => invariant.nonneg _ _) (fun _ => invariant.triangle _ _ _)
    (by simpa only [add_zero] using hp.add hq)

theorem Near.mul (hp : Near l p q) (hr : Near l r s) :
    Near l (fun i => p i * r i) (fun i => q i * s i) := by
  unfold Near at *
  exact squeeze_zero (fun _ => invariant.nonneg _ _) (fun _ => invariant.mul _ _ _ _)
    (by simpa only [add_zero] using hp.add hr)

theorem Near.inv (hp : Near l p q) : Near l (fun i => (p i)⁻¹) (fun i => (q i)⁻¹) := by
  simpa only [Near,invariant.inv] using hp

def Retains (K : ∀ i, Finset (Set (X i))) (p : ∀ i, Perm (X i)) :=
  ∀ i A, A ∈ K i → ∀ x, x ∈ A ↔ p i x ∈ A

theorem extend (ha : Subgroup.closure (Set.range a) = ⊤)
    (hm : ∀ g k : Γ, Tendsto (fun i => d (σ i g * σ i k) (σ i (g*k))) l (𝓝 0))
    (he : ∀ i, Result (σ i ∘ a) h (K i) (τ i))
    (hp : Tendsto (fun i => price (σ i ∘ a) (K i) (τ i)) l (𝓝 0)) :
    ∃ π : ∀ i, Γ → Perm (X i), (∀ g, Retains K (fun i => π i g)) ∧
      (∀ g, Near l (fun i => σ i g) (fun i => π i g)) ∧
      (∀ i, π i ∘ a = τ i) ∧
      ∀ g k, Tendsto (fun i => d (π i g * π i k) (π i (g*k))) l (𝓝 0) := by
  have ha' (j : I) : Near l (fun i => σ i (a j)) (fun i => τ i j) := by
    refine squeeze_zero (fun _ => invariant.nonneg _ _) (fun i => ?_) hp
    exact le_add_of_nonneg_of_le (density_nonneg _)
      (single_le_sum (f := fun j => density {x | σ i (a j) x ≠ τ i j x})
        (fun _ _ => density_nonneg _) (mem_univ j))
  have h₁ : Near l (fun i => σ i 1) (fun _ => 1) := by
    unfold Near
    have h (i) : d (σ i 1 * σ i 1) (σ i (1*1)) = d (σ i 1) 1 := by
      simpa only [mul_one] using invariant.left (σ i 1) (σ i 1) 1
    simpa only [h] using hm 1 1
  have hm' (g k : Γ) : Near l (fun i => σ i g * σ i k) (fun i => σ i (g*k)) := hm g k
  let P := fun g : Γ => ∃ p, Retains K p ∧ Near l (fun i => σ i g) p
  have hP (g : Γ) : P g := by
    apply Subgroup.closure_induction (k := Set.range a) (p := fun g _ => P g)
      _ _ _ _ (show g ∈ Subgroup.closure (Set.range a) by rw [ha];trivial)
    · rintro _ ⟨j,rfl⟩
      exact ⟨fun i => τ i j,fun i A hA => (he i).stable A hA j,ha' j⟩
    · exact ⟨fun _ => 1,fun _ _ _ _ => Iff.rfl,h₁⟩
    · rintro u v _ _ ⟨p,hr,hp⟩ ⟨q,hs,hq⟩
      exact ⟨fun i => p i * q i,fun i A hA x => (hs i A hA x).trans (hr i A hA _),
        (hm' u v).symm.trans (hp.mul hq)⟩
    · rintro u _ ⟨p,hr,hp⟩
      have ht := hm' u u⁻¹
      rw [mul_inv_cancel] at ht
      have ht' : Near l (fun i => σ i u⁻¹) (fun i => (σ i u)⁻¹) := by
        have h (i) : d (σ i u * σ i u⁻¹) 1 = d (σ i u⁻¹) (σ i u)⁻¹ := by
          simpa only [mul_inv_cancel] using invariant.left (σ i u) (σ i u⁻¹) (σ i u)⁻¹
        simpa only [Near,h] using ht.trans h₁
      refine ⟨fun i => (p i)⁻¹,?_,ht'.trans hp.inv⟩
      intro i A hA x
      simpa only [Perm.apply_inv_self] using (hr i A hA ((p i)⁻¹ x)).symm
  have hw (g : Γ) : ∃ p, Retains K p ∧ Near l (fun i => σ i g) p ∧
      ∀ j, a j = g → ∀ i, p i = τ i j := by
    by_cases he' : g ∈ Set.range a
    · obtain ⟨j,rfl⟩ := he'
      exact ⟨fun i => τ i j,fun i A hA => (he i).stable A hA j,ha' j,
        fun k hk i => (he i).same j k (congrArg (σ i) hk.symm)⟩
    · obtain ⟨p,hr,hp'⟩ := hP g
      exact ⟨p,hr,hp',fun j hj => (he' ⟨j,hj⟩).elim⟩
  choose π hr hn ht using hw
  exact ⟨fun i g => π g i,hr,hn,fun i => funext (fun j => ht _ j rfl i),
    fun g k => (((hn g).mul (hn k)).symm.trans (hm' g k)).trans (hn _)⟩

end LinearTest.Decomp

import Advance.PathIso

/-! # Matched finite-group labels by completing and rounding on the target

The fixed inverse substitution suffices to control every target generator
commutator. The selected maps between labels are canonical minimizers of
the original partial-intertwining error, not of an arbitrary completion. -/
noncomputable section
namespace LinearTest.Path
open Filter Equiv Hamming Finset ChartsRecovery Expand ExpanderMass
open scoped Classical Topology

variable {X Y Z : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    [∀ i, Nonempty (X i)] [∀ i, Nonempty (Y i)]
    {e : ∀ i, X i ↪ Z i} {f : ∀ i, Y i ↪ Z i}
    {U : ∀ i, Perm (Z i)} {I Γ : Type} [Fintype I] [Group Γ]
    {L : ∀ i, Slot (X i)} {M : ∀ i, Slot (Y i)}
    {σ : ∀ i, Γ → Perm (X i)} {τ : ∀ i, Γ → Perm (Y i)}
    {a : I → Γ}

theorem Square.move_commutator {p r : ∀ i, Perm (X i)} {q s : ∀ i, Perm (Y i)}
    (hp : Square e f U p q) (hr : Square e f U r s) (hc : Centralizes atTop p r) :
    Centralizes atTop q s := by
  have he := (hp.mul hr).congr hc (fixed_close _)
  exact he.unique (hr.mul hp)

theorem rounded (ha : Subgroup.closure (Set.range a) = ⊤)
    (hσ : Model σ atTop) (hs : Sound (fun i => σ i ∘ a) L)
    (ht : Sound (fun i => τ i ∘ a) M)
    (hu : Link e f U)
    (hb : ∀ j, ∃ g, Square e f U (fun i => σ i g) (fun i => τ i (a j))) :
    Carries e f U L M (transport e f U L M) := by
  apply best_carries
  intro x
  obtain ⟨q,hq⟩ := hu.complete (maps L x)
  have hc := from_generators a ha hσ (hs.comm x)
  have hd : Tendsto (fun i => defect (τ i ∘ a) (q i)) atTop (𝓝 0) := by
    apply defect_tends
    intro j
    obtain ⟨g,hg⟩ := hb j
    exact hq.move_commutator hg (hc g)
  obtain ⟨y,hy⟩ := ht.round q hd
  exact ⟨y,hq.congr (fixed_close _) hy.symm⟩

structure Matched (e : ∀ i, X i ↪ Z i) (f : ∀ i, Y i ↪ Z i) (U : ∀ i, Perm (Z i))
    (L : ∀ i, Slot (X i)) (M : ∀ i, Slot (Y i)) : Prop where
  forward : Carries e f U L M (transport e f U L M)
  reverse : Carries f e (fun i => (U i)⁻¹) M L (transport f e (fun i => (U i)⁻¹) M L)
  iso : ∀ᶠ i in atTop, IsIso (transport e f U L M i)
  inverse : ∀ᶠ i in atTop, Function.LeftInverse
    (transport f e (fun n => (U n)⁻¹) M L i) (transport e f U L M i)

theorem matched (ha : Subgroup.closure (Set.range a) = ⊤)
    (hσ : Model σ atTop) (hτ : Model τ atTop)
    (hs : Sound (fun i => σ i ∘ a) L) (ht : Sound (fun i => τ i ∘ a) M)
    (hu : Link e f U)
    (hf : ∀ j, ∃ g, Square e f U (fun i => σ i (a j)) (fun i => τ i g))
    (hb : ∀ j, ∃ g, Square f e (fun i => (U i)⁻¹) (fun i => τ i (a j)) (fun i => σ i g)) :
    Matched e f U L M := by
  have h₁ := rounded ha hσ hs ht hu (by
    intro j
    obtain ⟨g,hg⟩ := hb j
    refine ⟨g,?_⟩
    simpa only [inv_inv] using hg.symm)
  have h₂ := rounded ha hτ ht hs hu.symm (by
    intro j
    obtain ⟨g,hg⟩ := hf j
    exact ⟨g,hg.symm⟩)
  exact ⟨h₁,h₂,h₁.iso h₂ hs ht,h₁.reverse h₂ hs⟩

end LinearTest.Path

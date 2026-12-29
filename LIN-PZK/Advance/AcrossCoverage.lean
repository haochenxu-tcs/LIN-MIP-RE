import Advance.AcrossAmbient

/-! # A fixed word has a matched target on almost all repaired points. -/
noncomputable section
namespace LinearTest.Path
open Equiv Filter ExpanderMass PanelRepair Expand Hon.FiniteImage Test Atom
open scoped Classical Topology
set_option maxHeartbeats 105000
namespace Halo
variable {C Z : Type} {X W V : C → Type}
    [Fintype C] [Fintype Z] [Nonempty Z] [∀ c, Fintype (W c)]
    (e : ∀ c, X c ↪ Z) (α : ∀ c, X c ↪ W c) (γ : ∀ c, V c ↪ W c)

def omitted (P : C → Prop) : ℝ :=
  density (missing (fun c : {i // P i} => core e α γ c.val))

theorem omitted_nn (P : C → Prop) : 0 ≤ omitted e α γ P := density_nonneg _

theorem omitted_bound [∀ c, Nonempty (W c)] (h : Separate e) {ε : ℝ} (he : 0 ≤ ε)
    (ha : ∀ c, density (Set.range (α c))ᶜ ≤ ε)
    (hg : ∀ c, density (Set.range (γ c))ᶜ ≤ ε)
    (P : C → Prop) (D : Set Z) (hd : ∀ z, z ∉ D → ∃ c, P c ∧ z ∈ Set.range (e c)) :
    omitted e α γ P ≤ density D + ε + ε := by
  let A := {z | ∃ c, z ∈ component e α c '' (Set.range (γ c))ᶜ}
  have hb : density A ≤ ε := budget (component e α) (components_separate e α h) he
    _ hg _ (fun _ hz => hz)
  let B := base Z (Pieces α) '' D ∪ A
  have hc : density B ≤ density D + ε :=
    (density_union_bound (Set.Subset.refl B)).trans (add_le_add (image_small _ D) hb)
  refine (density_union_bound ?_).trans (add_le_add hc (added_small e α h he ha))
  intro t ht
  by_cases ht' : t ∈ Set.range (base Z (Pieces α))
  · obtain ⟨z,rfl⟩ := ht'
    left
    by_cases hz : z ∈ D
    · exact Or.inl ⟨_,hz,rfl⟩
    obtain ⟨c,hp,x,rfl⟩ := hd z hz
    refine Or.inr ⟨c,α c x,?_,component_old e α c x⟩
    rintro ⟨y,hy⟩
    apply ht ⟨c,hp⟩
    exact ⟨y,(congrArg (component e α c) hy).trans (component_old e α c x)⟩
  · exact Or.inr ht'
end Halo

namespace Network
variable {Γ I D J : Type} [Group Γ] [Fintype I] {a : I → Γ} {h : ℝ}
    {X : ℕ → Type} [∀ i, Fintype (X i)] {l : Filter ℕ}
    {T : Tower a h X l} {δ η : ℕ → ℝ} {U : ∀ i, D → Perm (X i)}
    (N : Network T U δ) (hG : Regulated N.G η) (z : ∀ i, J → Perm (X i))
    {r : ℕ → ℕ} {ε : ℕ → ℝ} (R : N.Sheet hG z r ε)

abbrev unmatched (w : W D) (i : ℕ) :=
  Halo.omitted (Store.raw (T.S (r i))) (fun A => (R i A).e)
    (Store.rest (T.S (r i)) (R i))
    (fun A => ∃ B, (T.S (r i)).Chain (U (r i)) (δ (r i)) w A B)

theorem covers_word [∀ i, Nonempty (X i)] (he : ∀ i, 0 < ε i) (ht : Tendsto ε atTop (𝓝 0))
    (hr : Tendsto r atTop l) (w : W D) :
    Tendsto (N.unmatched hG z R w) atTop (𝓝 0) := by
  have hu := ((((N.matching.skipped w).comp hr).add ht).add ht)
  rw [add_zero,add_zero] at hu
  refine squeeze_zero (fun i => Halo.omitted_nn _ _ _ _) (fun i => ?_) hu
  haveI : ∀ A, Nonempty (R i A).Z := fun A => ⟨(R i A).ne.choose⟩
  refine Halo.omitted_bound (Store.raw (T.S (r i))) (fun A => (R i A).e)
    (Store.rest _ (R i)) (Store.raw_separate _) (he i).le
    (fun A => (R i A).full) (fun A => (R i A).kept) _
    ((T.S (r i)).skipped (U (r i)) (δ (r i)) w) ?_
  intro x hx
  obtain ⟨A,B,hx,_,hp⟩ := not_not.mp hx
  exact ⟨A,⟨B,hp⟩,⟨x,hx⟩,rfl⟩
end Network
end LinearTest.Path

import Recovery.FrPatch

/-! P §5. A direct Hamming estimate for a conjugated native read. The
expanded component maps need not be bijective. Loss of injectivity is
charged to the failure of the reverse map, independently of the label. -/
noncomputable section
namespace LinearTest.Framing
open Finset Equiv ChartsRecovery BitGame Character
open scoped BigOperators Classical

theorem pull_ham {X Y A : Type} [Fintype X] [Fintype Y] (f g : Y → A)
    (j : X → Y) (i : Y → X) :
    ham (f ∘ j) (g ∘ j) ≤ ham (i ∘ j) id + ham f g := by
  -- Restrict to the points where i ∘ j acts as the identity.
  let t := univ.filter (fun x => f (j x) ≠ g (j x) ∧ i (j x) = x)
  have ht : t.card ≤ ham f g := by
    apply card_le_card_of_injOn j
    · intro x hx
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.1⟩
    · intro x hx y hy he
      exact (mem_filter.mp hx).2.2.symm.trans ((congrArg i he).trans (mem_filter.mp hy).2.2)
  apply le_trans _ (Nat.add_le_add_left ht _)
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro z hz
  by_cases h : i (j z) = z
  · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2,h⟩))
  · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _,h⟩))

theorem post_ham {X Y A : Type} [Fintype X] (f g : X → Y) (w : Y → A) :
    ham (w ∘ f) (w ∘ g) ≤ ham f g := by
  apply card_le_card
  intro x hx
  exact mem_filter.mpr ⟨mem_univ x,fun h => (mem_filter.mp hx).2 (congrArg w h)⟩

variable {B Ω : Type} [CommGroup B] {p : ℕ} [Fact p.Prime]
    (P Q : Patch Ω B p) (j : Fin P.size → Fin Q.size) (i : Fin Q.size → Fin P.size)

def native (P : Patch Ω B p) (U : Perm Ω) (b : B) : ℕ :=
  ham (U ∘ P.link) (P.link ∘ P.τ (b⁻¹))

def drift (V : Perm Ω) := ham (V ∘ P.link) (Q.link ∘ j)

/-- The first term tests the actual ambient word identity. The labels
only enter through the native discrepancy at the endpoint. -/
def moveCost [Fintype B] (u : MulAut B) (V U R : Perm Ω) (b : B) :=
  ham ((V * U) ∘ P.link) ((R * V) ∘ P.link) + 2 * drift P Q j V +
    (ham (i ∘ j) id + native Q R b) + shiftDefect P (turn Q u) j

theorem move_bound [Fintype B] (u : MulAut B) (V U R : Perm Ω) (b : B) :
    native P U (u b) ≤ moveCost P Q j i u V U R b := by
  let t := P.τ ((u b)⁻¹)
  let v := Q.τ (b⁻¹)
  have hs : ham (v ∘ j) (j ∘ t) ≤ shiftDefect P (turn Q u) j := by
    have he : (turn Q u).τ ((u b)⁻¹) = v := by
      change Q.τ (u.symm ((u b)⁻¹)) = Q.τ (b⁻¹)
      rw [map_inv,MulEquiv.symm_apply_apply]
    have hd := le_sup (s := univ) (f := fun c => ham ((turn Q u).τ c ∘ j) (j ∘ P.τ c))
      (mem_univ ((u b)⁻¹))
    dsimp only at hd
    rw [he] at hd
    exact hd
  let F := (V * U) ∘ P.link
  let G := (R * V) ∘ P.link
  let H := R ∘ Q.link ∘ j
  let I := Q.link ∘ v ∘ j
  let J := Q.link ∘ j ∘ t
  let K := V ∘ P.link ∘ t
  have h0 : native P U (u b) ≤ ham F K := by
    unfold native ham
    apply card_le_card
    intro x hx
    exact mem_filter.mpr ⟨mem_univ x,fun h => (mem_filter.mp hx).2 (V.injective h)⟩
  have h1 : ham G H ≤ drift P Q j V := post_ham _ _ R
  have h2 : ham H I ≤ ham (i ∘ j) id + native Q R b :=
    pull_ham (R ∘ Q.link) (Q.link ∘ v) j i
  have h3 : ham I J ≤ shiftDefect P (turn Q u) j := (post_ham _ _ Q.link).trans hs
  have h4 : ham J K ≤ drift P Q j V := by
    rw [ham_symm]
    exact ham_perm (V ∘ P.link) (Q.link ∘ j) t
  change native P U (u b) ≤ ham F G + 2 * drift P Q j V +
    (ham (i ∘ j) id + native Q R b) + shiftDefect P (turn Q u) j
  have a := ham_triangle F G K
  have c := ham_triangle G H K
  have d := ham_triangle H I K
  have e := ham_triangle I J K
  omega

/-- The overlap of two different local shifts as seen by the link. This
allows deletions or collisions on part of the domain. -/
def overlap [Fintype B] (P : Patch Ω B p) :=
  univ.sup fun a : B => univ.sup fun b : B =>
    if a = b then 0 else P.size - ham (P.link ∘ P.τ a⁻¹) (P.link ∘ P.τ b⁻¹)

theorem separate [Fintype B] (b c : B) (U : Perm Ω) (hne : b ≠ c) :
    P.size ≤ overlap P + native P U b + native P U c := by
  have hx : P.size - ham (P.link ∘ P.τ b⁻¹) (P.link ∘ P.τ c⁻¹) ≤ overlap P := by
    unfold overlap
    refine le_trans ?_ (le_sup (s := univ) (f := fun a : B => univ.sup fun z : B =>
      if a = z then 0 else P.size - ham (P.link ∘ P.τ a⁻¹) (P.link ∘ P.τ z⁻¹)) (mem_univ b))
    simpa only [if_neg hne] using (le_sup (s := univ) (f := fun z : B =>
      if b = z then 0 else P.size - ham (P.link ∘ P.τ b⁻¹) (P.link ∘ P.τ z⁻¹)) (mem_univ c))
  have hh := ham_triangle (P.link ∘ P.τ b⁻¹) (U ∘ P.link) (P.link ∘ P.τ c⁻¹)
  rw [ham_symm (P.link ∘ P.τ b⁻¹) (U ∘ P.link)] at hh
  unfold native
  omega

end LinearTest.Framing

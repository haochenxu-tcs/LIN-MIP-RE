import Advance.Across
import Advance.ControlLimits

/-! # Passing to the common parts of a fixed chain of partial matchings -/
noncomputable section
namespace LinearTest.Path
open Filter Equiv Hamming Finset Expand Decomp ExpanderMass Test Atom
open Words (word)
open scoped Classical Topology

variable {Γ I D : Type} [Fintype I] {a : I → Γ} {h : ℝ}
    {X : ℕ → Type} [∀ i, Fintype (X i)]
    {S : ∀ i, Stage a h (X i)} {δ : ℕ → ℝ} {U : ∀ i, D → Perm (X i)}
    {A B : ∀ n, (S n).Cell}

def execute (U : ∀ i, D → Perm (X i)) (w : W D) := fun i => word (orient (U i)) w

theorem link_refl (he : ∀ᶠ i in atTop, A i = B i) :
    Link (includeCell S A) (includeCell S B) (fun _ => 1) := by
  constructor
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [he] with i hi
    have he' : ∀ x, (1 : Perm (X i)) (includeCell S A i x) ∈ Set.range (includeCell S B i) := by
      intro x
      rw [includeCell_mem,← hi]
      exact x.property
    simp only [he',not_true]
    simp [density,points]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [he] with i hi
    have he' : ∀ x, (1 : Perm (X i))⁻¹ (includeCell S B i x) ∈ Set.range (includeCell S A i) := by
      intro x
      rw [includeCell_mem,hi]
      exact x.property
    simp only [he',not_true]
    simp [density,points]

theorem link_chain (hd : Tendsto δ atTop (𝓝 0)) {w : W D}
    (hp : ∀ᶠ i in atTop, (S i).Chain (U i) (δ i) w (A i) (B i)) :
    Link (includeCell S A) (includeCell S B) (execute U w) := by
  induction w generalizing B with
  | nil => exact link_refl (hp.mono fun _ hi => Stage.chain_nil.mp hi)
  | cons z w ih =>
    let P (i : ℕ) (C : (S i).Cell) := (S i).Chain (U i) (δ i) w (A i) C ∧
      (S i).Pair (orient (U i) z) (δ i) C (B i)
    let C := fun i => if H : ∃ C, P i C then H.choose else A i
    have hc : ∀ᶠ i in atTop, P i (C i) := by
      filter_upwards [hp] with i hi
      have he : ∃ C, P i C := Stage.chain_cons.mp hi
      rw [show C i = he.choose by unfold C;rw [dif_pos he]]
      exact he.choose_spec
    have h₁ := ih (B:=C) (hc.mono fun _ hi => hi.1)
    have h₂ : Link (includeCell S C) (includeCell S B) (fun i => orient (U i) z) :=
      Link.of_pairs (hc.mono fun _ hi => hi.2) hd
    exact h₁.compose h₂

end LinearTest.Path

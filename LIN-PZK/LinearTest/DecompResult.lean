import LinearTest.DecompCut

/-! # The output objects in the labelled expander decomposition -/
noncomputable section
namespace LinearTest.Decomp
open ExpanderMass Finset Equiv
open scoped Classical

variable {I X : Type} [Fintype I] [Fintype X]

def missing (K : Finset (Set X)) : Set X := {x | ∀ A ∈ K, x ∉ A}

def price (σ : I → Perm X) (K : Finset (Set X)) (τ : I → Perm X) : ℝ :=
  density (missing K) + ∑ i, density {x | σ i x ≠ τ i x}

/-- The output consists of retained nonempty components. All other
points become isolated. Original arrows inside a component are kept.
The completion respects any pre-existing identifications among labels,
including identity and inverse labels. -/
structure Result (σ : I → Perm X) (h : ℝ) (K : Finset (Set X)) (τ : I → Perm X) : Prop where
  disj : (↑K : Set (Set X)).PairwiseDisjoint id
  ne : ∀ A ∈ K, A.Nonempty
  stable : ∀ A ∈ K, ∀ i x, x ∈ A ↔ τ i x ∈ A
  preserve : ∀ A ∈ K, ∀ i x, x ∈ A → σ i x ∈ A → τ i x = σ i x
  expand : ∀ A, ∀ ha : A ∈ K, Expands (fun i => (τ i).subtypePerm (stable A ha i)) h
  fixed : ∀ x ∈ missing K, ∀ i, τ i x = x
  ident : ∀ i, σ i = 1 → τ i = 1
  inverse : ∀ i j, σ j = (σ i)⁻¹ → τ j = (τ i)⁻¹
  same : ∀ i j, σ i = σ j → τ i = τ j

end LinearTest.Decomp

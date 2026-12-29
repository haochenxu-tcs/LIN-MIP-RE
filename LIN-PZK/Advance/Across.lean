import Advance.AcrossCompose

/-! # Matched components of the expanding tower satisfy the link hypotheses

Both directions are measured inside their respective source cells.
A uniform lower bound on the mass of a cell in the ambient space is
unnecessary. -/
noncomputable section
namespace LinearTest.Path
open Equiv Filter ExpanderMass ChartsRecovery Expand Component
open scoped Classical Topology

variable {Γ I : Type} [Fintype I] {a : I → Γ} {h : ℝ}
    {Z : ℕ → Type} [∀ i, Fintype (Z i)]
    (S : ∀ i, Stage a h (Z i)) (A B : ∀ i, (S i).Cell)
    (U : ∀ i, Perm (Z i))

def includeCell (i : ℕ) : (S i).Space (A i) ↪ Z i :=
  Function.Embedding.subtype (fun x => x ∈ (A i).val)

theorem includeCell_mem (i : ℕ) (x : Z i) :
    x ∈ Set.range (includeCell S A i) ↔ x ∈ (A i).val := by
  constructor
  · rintro ⟨y,rfl⟩
    exact y.property
  · intro hx
    exact ⟨⟨x,hx⟩,rfl⟩

theorem includeCell_error (i : ℕ) :
    density {x | U i (includeCell S A i x) ∉ Set.range (includeCell S B i)} =
    1 - mass ((S i).target (U i) (A i)) (some (B i)) := by
  rw [mass,← density_compl]
  apply congrArg density
  ext x
  exact not_congr ((includeCell_mem S B i _).trans ((S i).location (B i) _).symm)

variable {S A B U} {δ : ℕ → ℝ}
theorem Link.of_pairs (hp : ∀ᶠ i in atTop, (S i).Pair (U i) (δ i) (A i) (B i))
    (hd : Tendsto δ atTop (𝓝 0)) : Link (includeCell S A) (includeCell S B) U := by
  constructor
  · refine squeeze_zero' (Eventually.of_forall fun _ => density_nonneg _) ?_ hd
    filter_upwards [hp] with i hi
    rw [includeCell_error]
    linarith only [hi.1]
  · refine squeeze_zero' (Eventually.of_forall fun _ => density_nonneg _) ?_ hd
    filter_upwards [hp] with i hi
    rw [includeCell_error S B A (fun n => (U n)⁻¹)]
    linarith only [hi.2]

end LinearTest.Path

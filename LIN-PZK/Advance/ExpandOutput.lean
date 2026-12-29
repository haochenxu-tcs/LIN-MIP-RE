import Advance.ExpandEdits

/-! # Output type of the free expanding core on a common enlargement -/
noncomputable section
namespace LinearTest.Expand
open Filter Hamming ExpanderMass Decomp Equiv Finset
open scoped Classical Topology BigOperators

variable {J I : Type} [Fintype I] {X : ℕ → Type} [∀ i, Fintype (X i)]
    {δ : ℕ → ℝ} {σ : ∀ i, I → Perm (X i)}
    (M : ∀ i, Marks J I (X i) (σ i) (δ i))

structure Ready (h : ℝ) (k : ℕ) where
  Z : ℕ → Type
  fin : ∀ n, Fintype (Z n)
  e : ∀ n, X (n+k) ↪ Z n
  Y : ∀ n, Set (Z n)
  ne : ∀ n, (Y n).Nonempty
  act : ∀ n, PanelRepair.Free (M (n+k)).A ↥(Y n)
  τ : ∀ n, I → Perm ↥(Y n)
  exact_comm : ∀ n j a x, τ n j ((act n).act a x) = (act n).act a (τ n j x)
  expand : ∀ n, Expands (τ n) (h/8)
  ratio : Tendsto (fun n => (Fintype.card (Z n) : ℝ) / Fintype.card (X (n+k))) atTop (𝓝 1)
  cover : Tendsto (fun n => density (Y n)) atTop (𝓝 1)
  edit : ∀ j, Tendsto (fun n => density {x : X (n+k) |
    ¬∃ hx : e n x ∈ Y n, (τ n j ⟨e n x,hx⟩).val = e n (σ (n+k) j x)}) atTop (𝓝 0)
  marks : ∀ a : ∀ n, (M (n+k)).A, Tendsto (fun n => density {x : X (n+k) |
    ¬∃ hx : e n x ∈ Y n, ((act n).act (a n) ⟨e n x,hx⟩).val =
      e n ((M (n+k)).V (a n) x)}) atTop (𝓝 0)

attribute [instance] Ready.fin

end LinearTest.Expand

import Advance.LineNetwork
import Advance.LineFrame

/-! # Both orientations of every fixed network word normalize the same algebra -/
noncomputable section
namespace LinearTest.Path.Network
open Matrix Filter ExpanderMass PanelRepair Expand Hon.FiniteImage Test Atom
open scoped Matrix Classical Topology
set_option maxHeartbeats 260000
set_option synthInstance.maxSize 4096

variable {Γ I D J : Type} [Group Γ] [Fintype I] {a : I → Γ} {h : ℝ}
    {X : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] {l : Filter ℕ}
    {T : Tower a h X l} {δ η : ℕ → ℝ} {U : ∀ i, D → Equiv.Perm (X i)}
    (N : Network T U δ) (hG : Regulated N.G η) (z : ∀ i, J → Equiv.Perm (X i))
    {r : ℕ → ℕ} {ε : ℕ → ℝ} (R : N.Sheet hG z r ε)

abbrev algebraAt (i : ℕ) :=
  shiftAlgebra (N.embed hG z R i) (fun A => (R i A).act)

abbrev matrixWord (w : W D) (i : ℕ) :=
  pointUnitary (N.step hG z R w i)

theorem frame_word (he : ∀ i, 0 < ε i) (ht : Tendsto ε atTop (𝓝 0))
    (hr : Tendsto r atTop l) (w : W D) :
    Frame.Normalizes atTop (N.algebraAt hG z R) (N.matrixWord hG z R w) ∧
    Frame.Normalizes atTop (N.algebraAt hG z R) (fun i => (N.matrixWord hG z R w i)⁻¹) := by
  have hN (v : W D) :
      Frame.Normalizes atTop (N.algebraAt hG z R) (N.matrixWord hG z R v) :=
    to_frame_normalizer (e:=N.embed hG z R) (P:=fun i A => (R i A).act)
      (Y:=N.step hG z R v) (fun _ h => N.normalizes hG z R he ht hr v h)
  have hi : (fun i => (N.matrixWord hG z R w i)⁻¹) =
      N.matrixWord hG z R (Test.inv w) := by
    funext i
    rw [matrixWord,matrixWord,← pointUnitary_inv,N.word_eq,N.word_eq,Test.inv_eval]
  rw [hi]
  exact ⟨hN w,hN _⟩

theorem algebraAt_closed (i : ℕ) :
    ∀ M ∈ N.algebraAt hG z R i, Mᴴ ∈ N.algebraAt hG z R i :=
  shiftAlgebra_closed (Store.separate _ (R i)) (fun A => (R i A).act)

theorem algebraAt_abelian (i : ℕ) :
    ∀ M ∈ N.algebraAt hG z R i, ∀ B ∈ N.algebraAt hG z R i, Commute M B :=
  shiftAlgebra_abelian (N.embed hG z R i) (fun A => (R i A).act)

end LinearTest.Path.Network

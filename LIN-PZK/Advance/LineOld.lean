import Advance.LineApplied
import Advance.LineMove

/-! # The second external correction using only old Hamming defects -/
noncomputable section
namespace LinearTest.Path
open Matrix Finset Equiv Filter Atom Correction
open scoped Matrix Classical Topology
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 4096

namespace Network
open Expand Test
open scoped BigOperators

variable {Γ I D J : Type} [Group Γ] [Fintype I] {a : I → Γ} {h : ℝ}
    {X : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] {l : Filter ℕ}
    {T : Tower a h X l} {δ η : ℕ → ℝ} {U : ∀ i, D → Perm (X i)}
    (N : Network T U δ) (hG : Regulated N.G η) (z : ∀ i, J → Perm (X i))
    {r : ℕ → ℕ} {ε : ℕ → ℝ} (R : N.Sheet hG z r ε)
    {G : Type} [Group G] [Countable G] {S : Set G}
    {F : ℕ → Type} [∀ i, Fintype (F i)] [∀ i, Group (F i)]

theorem corrected_old (he : ∀ i, 0 < ε i) (ht : Tendsto ε atTop (𝓝 0))
    (hr : Tendsto r atTop l) (w : G → W D)
    (hg : RelativeT.Property G ⊤) (hS : Subgroup.closure S = ⊤)
    (q : ∀ i, G →* F i) (hq : ∀ i, Function.Surjective (q i))
    (V : ∀ i, F i → Perm (X (r i)))
    (hx : Tendsto (fun i => 𝔼 a, permutationDefect (V i) a) atTop (𝓝 0))
    (ha : ∀ g ∈ S, Tendsto (fun i => permutationDefect (V i) (q i g)) atTop (𝓝 0))
    (hy : ∀ g ∈ S, Tendsto (fun i => Hamming.d
      (execute U (w g) (r i)) (V i (q i g))) atTop (𝓝 0)) :
    ∀ ν : ∀ i, F i → ℝ, (∀ i g, 0 ≤ ν i g) → (∀ i, ∑ g, ν i g = 1) →
      Tendsto (fun i => ∑ a, ν i a * permutationDefect (V i) a) atTop (𝓝 0) →
      (∀ s : ∀ i, unitaryGroup (N.Extended hG z R i) ℂ,
        (∀ i, (s i).val ∈ N.algebraAt hG z R i) →
        (∀ i, (s i).val.IsHermitian) →
        ∃ M : ∀ i, F i → Matrix (N.Extended hG z R i) (N.Extended hG z R i) ℂ,
          (∀ i g, M i g ∈ N.algebraAt hG z R i) ∧
          Tendsto (fun i => ∑ g, ν i g * Internal.delta
            (pointUnitary (Store.move _ (R i) (V i g)) * s i * (pointUnitary (Store.move _ (R i) (V i g)))⁻¹).val (M i g)^2) atTop (𝓝 0)) ∧
      (∀ K : ∀ i, unitaryGroup (N.Extended hG z R i) ℂ,
        (∀ g ∈ S, Tendsto (fun i => HS.dist₂
          (N.matrixWord hG z R (w g) i * K i)
          (K i * N.matrixWord hG z R (w g) i)) atTop (𝓝 0)) →
        Tendsto (fun i => ∑ g, ν i g * HS.dist₂
          (pointUnitary (Store.move _ (R i) (V i g)) * K i) (K i * pointUnitary (Store.move _ (R i) (V i g)))^2) atTop (𝓝 0)) := by
  let B := fun i => Halo.Pieces (fun A => (R i A).e)
  intro ν hn hν htest
  exact N.corrected_words hG z R he ht hr w hg hS q hq (enlargedQuery B V)
    (enlarged_eta B V hx) (fun g h => enlarged_etaAt B V _ (ha g h))
    (fun g h => enlarged_distance B (fun i => execute U (w g) (r i))
      (fun i => V i (q i g)) (hy g h))
    ν hn hν (enlarged_etaLaw B V hn htest)

end Network
end LinearTest.Path

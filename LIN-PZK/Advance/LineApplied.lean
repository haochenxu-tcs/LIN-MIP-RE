import Advance.LineWord
import Advance.LineGTwo

/-! # Fixed controls of the common network as the structural anchors of G.2 -/
noncomputable section
namespace LinearTest.Path
open Matrix Finset Equiv Filter Atom Correction
open scoped Matrix Classical Topology
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 4096

namespace Network
open Expand Test

variable {Γ I D J : Type} [Group Γ] [Fintype I] {a : I → Γ} {h : ℝ}
    {X : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] {l : Filter ℕ}
    {T : Tower a h X l} {δ η : ℕ → ℝ} {U : ∀ i, D → Perm (X i)}
    (N : Network T U δ) (hG : Regulated N.G η) (z : ∀ i, J → Perm (X i))
    {r : ℕ → ℕ} {ε : ℕ → ℝ} (R : N.Sheet hG z r ε)
    {G : Type} [Group G] [Countable G] {S : Set G}
    {F : ℕ → Type} [∀ i, Fintype (F i)] [∀ i, Group (F i)]

theorem corrected_words (he : ∀ i, 0 < ε i) (ht : Tendsto ε atTop (𝓝 0))
    (hr : Tendsto r atTop l) (w : G → W D)
    (hg : RelativeT.Property G ⊤) (hS : Subgroup.closure S = ⊤)
    (q : ∀ i, G →* F i) (hq : ∀ i, Function.Surjective (q i))
    (V : ∀ i, F i → unitaryGroup (N.Extended hG z R i) ℂ)
    (hx : Tendsto (fun i => eta (V i)) atTop (𝓝 0))
    (ha : ∀ g ∈ S, Tendsto (fun i => etaAt (V i) (q i g)) atTop (𝓝 0))
    (hy : ∀ g ∈ S, Tendsto (fun i => HS.dist₂
      (N.matrixWord hG z R (w g) i) (V i (q i g))) atTop (𝓝 0)) :
    ∀ ν : ∀ i, F i → ℝ, (∀ i g, 0 ≤ ν i g) → (∀ i, ∑ g, ν i g = 1) →
      Tendsto (fun i => etaLaw (V i) (ν i)) atTop (𝓝 0) →
      (∀ s : ∀ i, unitaryGroup (N.Extended hG z R i) ℂ,
        (∀ i, (s i).val ∈ N.algebraAt hG z R i) →
        (∀ i, (s i).val.IsHermitian) →
        ∃ M : ∀ i, F i → Matrix (N.Extended hG z R i) (N.Extended hG z R i) ℂ,
          (∀ i g, M i g ∈ N.algebraAt hG z R i) ∧
          Tendsto (fun i => ∑ g, ν i g * Internal.delta
            (V i g * s i * (V i g)⁻¹).val (M i g)^2) atTop (𝓝 0)) ∧
      (∀ K : ∀ i, unitaryGroup (N.Extended hG z R i) ℂ,
        (∀ g ∈ S, Tendsto (fun i => HS.dist₂
          (N.matrixWord hG z R (w g) i * K i)
          (K i * N.matrixWord hG z R (w g) i)) atTop (𝓝 0)) →
        Tendsto (fun i => ∑ g, ν i g * HS.dist₂
          (V i g * K i) (K i * V i g)^2) atTop (𝓝 0)) := by
  haveI : ∀ i, Nonempty (N.Extended hG z R i) := fun i =>
    ⟨Store.old _ (R i) (Classical.arbitrary (X (r i)))⟩
  exact corrected_shift_anchors (N.algebraAt hG z R) (N.algebraAt_closed hG z R)
    (N.algebraAt_abelian hG z R) hg hS q hq V (fun g => N.matrixWord hG z R (w g))
    hx ha hy (fun g _ => (N.frame_word hG z R he ht hr (w g)).1)
    (fun g _ => (N.frame_word hG z R he ht hr (w g)).2)

end Network
end LinearTest.Path

import Advance.LineDirac
import Advance.TransAnchors

/-! # Arbitrary external residues, using the literal controls of the actual readout -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 650000

namespace LinearTest.Hon.Generate
open Test Words BitGame Lift Draw ChartsRecovery Parity Filter Atom Equiv Matrix Expand Path
open scoped Classical Topology
attribute [local instance high] LinearTest.Path.Network.pointDecEq
attribute [local irreducible] System.time

variable {r k p : ℕ} [Fact p.Prime] {J O : Type} [Fintype J]
    (σ : J → Shape r) (P : Relators r J (H r p J))
    (C : Laws (directionMap r p J)) (B : Family r k O J) (ℓ : ℕ)
    {l : Filter ℕ} {R : Plan.Presentation.MatrixData ((concrete k p σ P C).pad B) p}
    {S : ∀ i, ((concrete k p σ P C).pad B i).Points p} {d : ℕ → ℝ}
    (hs : ((concrete k p σ P C).presentation B ℓ).Readout R l S d)
    {Γ I K : Type} [Group Γ] [Fintype I] {a : I → Γ} {h : ℝ}
    {T : Tower a h (fun i => Pt (S i).dim) l} {δ η : ℕ → ℝ}
    (N : Network T (onControls σ P C B S) δ) (hG : Regulated N.G η)
    (z : ∀ i, K → Perm (Pt (S i).dim))
    {u : ℕ → ℕ} {ε : ℕ → ℝ} (R' : N.Sheet hG z u ε)

include hs
theorem external_fixed (he : ∀ i, 0 < ε i)
    (ht : Tendsto ε atTop (𝓝 0)) (hr : Tendsto u atTop l)
    (s : ∀ i, unitaryGroup (N.Extended hG z R' i) ℂ)
    (hm : ∀ i, (s i).val ∈ N.algebraAt hG z R' i)
    (hh : ∀ i, (s i).val.IsHermitian)
    (g : ∀ i, GroupAt ((concrete k p σ P C).pad B (u i)).m) :
    ∃ M : ∀ i, Matrix (N.Extended hG z R' i) (N.Extended hG z R' i) ℂ,
      (∀ i, M i ∈ N.algebraAt hG z R' i) ∧
      Tendsto (fun i => Internal.delta
        (pointUnitary (Store.move _ (R' i) ((S (u i)).external (g i))) * s i *
         (pointUnitary (Store.move _ (R' i) ((S (u i)).external (g i))))⁻¹).val
        (M i)^2) atTop (𝓝 0) :=
  N.sign_readout hG z R' hs he ht hr (anchorWords r)
    (anchorWords_limit σ P C B ℓ hs) s hm hh g

theorem external_comm (he : ∀ i, 0 < ε i)
    (ht : Tendsto ε atTop (𝓝 0)) (hr : Tendsto u atTop l)
    (V : ∀ i, unitaryGroup (N.Extended hG z R' i) ℂ)
    (hc : ∀ x ∈ Set.range Draw.choose, Tendsto (fun i => HS.dist₂
          (N.matrixWord hG z R' (anchorWords r x) i * V i)
          (V i * N.matrixWord hG z R' (anchorWords r x) i)) atTop (𝓝 0))
    (g : ∀ i, GroupAt ((concrete k p σ P C).pad B (u i)).m) :
    Tendsto (fun i => HS.dist₂
      (pointUnitary (Store.move _ (R' i) ((S (u i)).external (g i))) * V i)
      (V i * pointUnitary (Store.move _ (R' i) ((S (u i)).external (g i))))^2)
      atTop (𝓝 0) :=
  N.comm_readout hG z R' hs he ht hr (anchorWords r)
    (anchorWords_limit σ P C B ℓ hs) V hc g

end LinearTest.Hon.Generate

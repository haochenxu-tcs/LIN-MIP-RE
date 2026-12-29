import Advance.LineReadout
import Recovery.TSL3

/-! # G.2 for all laws on the actual reduction groups, supplied by the same point readout -/
noncomputable section
namespace LinearTest.Path.Network
open Matrix Finset Equiv Filter Atom Draw Expand Test
open scoped Matrix Classical Topology BigOperators
attribute [local instance] Draw.gamma_countable
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 4096

local instance (priority := high) pointDecEq {A : Type} (m : A → ℕ) : DecidableEq (Pt m) :=
  Classical.typeDecidableEq _

variable {r k p L : ℕ} [Fact p.Prime] {O : Type} {P : ℕ → Plan r k O}
    {D : Plan.Presentation P L} {l : Filter ℕ} {R : Plan.Presentation.MatrixData P p}
    {S : ∀ i, (P i).Points p} {d : ℕ → ℝ}
    {Γ I C J : Type} [Group Γ] [Fintype I] {a : I → Γ} {h : ℝ}
    {T : Tower a h (fun i => Pt (S i).dim) l} {δ η : ℕ → ℝ}
    {U : ∀ i, C → Perm (Pt (S i).dim)}
    (N : Network T U δ) (hG : Regulated N.G η) (z : ∀ i, J → Perm (Pt (S i).dim))
    {u : ℕ → ℕ} {ε : ℕ → ℝ} (R' : N.Sheet hG z u ε)

theorem corrected_readout (hs : D.Readout R l S d) (he : ∀ i, 0 < ε i)
    (ht : Tendsto ε atTop (𝓝 0)) (hr : Tendsto u atTop l) (w : Gamma → W C)
    (hy : ∀ g ∈ Set.range Draw.choose, Tendsto (fun i => Hamming.d
      (execute U (w g) i) ((S i).external (reduction (P i).m g))) l (𝓝 0)) :
    ∀ ν : ∀ i, GroupAt (P (u i)).m → ℝ, (∀ i g, 0 ≤ ν i g) → (∀ i, ∑ g, ν i g = 1) →
      (∀ s : ∀ i, unitaryGroup (N.Extended hG z R' i) ℂ,
        (∀ i, (s i).val ∈ N.algebraAt hG z R' i) →
        (∀ i, (s i).val.IsHermitian) →
        ∃ M : ∀ i, GroupAt (P (u i)).m → Matrix (N.Extended hG z R' i) (N.Extended hG z R' i) ℂ,
          (∀ i g, M i g ∈ N.algebraAt hG z R' i) ∧
          Tendsto (fun i => ∑ g, ν i g * Internal.delta
            (pointUnitary (Store.move _ (R' i) ((S (u i)).external g)) * s i * (pointUnitary (Store.move _ (R' i) ((S (u i)).external g)))⁻¹).val (M i g)^2) atTop (𝓝 0)) ∧
      (∀ K : ∀ i, unitaryGroup (N.Extended hG z R' i) ℂ,
        (∀ g ∈ Set.range Draw.choose, Tendsto (fun i => HS.dist₂
          (N.matrixWord hG z R' (w g) i * K i)
          (K i * N.matrixWord hG z R' (w g) i)) atTop (𝓝 0)) →
        Tendsto (fun i => ∑ g, ν i g * HS.dist₂
          (pointUnitary (Store.move _ (R' i) ((S (u i)).external g)) * K i) (K i * pointUnitary (Store.move _ (R' i) ((S (u i)).external g)))^2) atTop (𝓝 0)) := by
  haveI : ∀ i, Nonempty (Pt (S i).dim) := by
    intro i
    apply Fintype.card_pos_iff.mp
    have h := hs.positive i
    unfold Atom.N at h
    exact_mod_cast h
  obtain ⟨hx,ha,hl⟩ := hs.external_laws hr
  intro ν hn hν
  exact N.corrected_old hG z R' he ht hr w Kazhdan.sl3_property Draw.choose_generates
    (fun i => reduction (P (u i)).m) (fun i => reduction_surjective (P (u i)).pos)
    (fun i => (S (u i)).external) hx (fun g _ => ha (fun i => reduction (P (u i)).m g))
    (fun g hg => (hy g hg).comp hr) ν hn hν (hl ν hn hν)

end LinearTest.Path.Network

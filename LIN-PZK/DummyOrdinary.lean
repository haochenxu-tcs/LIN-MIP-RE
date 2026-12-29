import DummyReadout
import Advance.Realize
import Recovery.TimeHon

/-!
# Passing to an ordinary subsequence while preserving auxiliary losses

A filter smaller than the tail filter supplies the structural readout and a
further loss, such as the failure of the indexed arithmetic tests. The chosen
strictly increasing subsequence works for both at once.
-/

noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 200000
namespace PZK.Dummy

open LinearTest LinearTest.Draw LinearTest.ChartsRecovery
  LinearTest.Recovery Filter
open scoped Classical Topology

attribute [local irreducible] Hon.System.time Hon.System.span

section Any
variable {r k L p : ℕ} [Fact p.Prime] {O : Type} {P : ℕ → Plan r k O}
  (D : Plan.Presentation P L) {l : Filter ℕ} [NeBot l]
  {R : Plan.Presentation.MatrixData P p} {S : ∀ i, (P i).Points p} {d e : ℕ → ℝ}

theorem ordinary (hl : l ≤ atTop) (ha : HasAnchor D) (hs : D.Readout R l S d)
    (he : Tendsto e l (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (D.along φ).Readout (fun i => R (φ i)) atTop (fun i => S (φ i)) (d ∘ φ) ∧
      Tendsto (e ∘ φ) atTop (𝓝 0) := by
  obtain ⟨c,hc,ht⟩ := realize D ha hs
  let f : ℕ → ℕ → ℝ
    | 0 => e
    | j+1 => c j
  have hf (j : ℕ) : Tendsto (f j) l (𝓝 0) := by
    cases j with
    | zero => exact he
    | succ j => exact hc j
  obtain ⟨φ,hφ,h⟩ := Recovery.diagonal hl f hf
  exact ⟨φ,hφ,ht φ (fun j => h (j+1)),h 0⟩

omit [NeBot l] in
theorem readout_transport (E : Plan.Presentation P L) (h : D.Readout R l S d)
    (hn : D.name = E.name) (hu : D.u = E.u) (hv : D.v = E.v) : E.Readout R l S d := by
  refine ⟨h.positive,h.dimension,h.decay,h.product,h.offsets,h.signal,?_,?_,?_⟩
  · unfold Plan.Presentation.tests
    rw [← hn,← hu,← hv]
    exact h.allLoss
  · rw [← hu,← hv]
    exact h.loss
  · rw [← hn,← hu,← hv]
    exact h.comm

end Any

section Generic
variable {r k p : ℕ} [Fact p.Prime] {J H O : Type} [Fintype J] [Fintype H]
    (A : Hon.System r k J H) (B : Hon.Family r k O J) (ℓ : ℕ)
    {l : Filter ℕ} [NeBot l] {R : Plan.Presentation.MatrixData (A.pad B) p}
    {S : ∀ i, (A.pad B i).Points p} {d e : ℕ → ℝ}

theorem along_v (φ : ℕ → ℕ) :
    ((A.presentation B ℓ).along φ).v = (A.presentation (B.along φ) ℓ).v := by
  funext i z
  change (A.roster B).sample (φ i) z = (A.roster (B.along φ)).sample i z
  unfold Plan.Roster.sample Plan.Roster.emit
  rw [Time.Structural.source_eq,Time.Structural.source_eq]
  rfl

theorem ordinary_system (hl : l ≤ atTop) (ha : A.ExternalSplit)
    (hs : (A.presentation B ℓ).Readout R l S d) (he : Tendsto e l (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (A.presentation (B.along φ) ℓ).Readout (fun i => R (φ i)) atTop
        (fun i => S (φ i)) (d ∘ φ) ∧ Tendsto (e ∘ φ) atTop (𝓝 0) := by
  obtain ⟨φ,hφ,h,hv⟩ := ordinary _ hl (roster_anchor A B ℓ ha) hs he
  exact ⟨φ,hφ,readout_transport _ _ h rfl rfl (along_v A B ℓ φ),hv⟩

end Generic

section Concrete
open LinearTest.Hon LinearTest.Hon.Generate LinearTest.Hon.Lift

variable {r k p : ℕ} [Fact p.Prime] {J O : Type} [Fintype J]
    (σ : J → Shape r) (P : Relators r J (H r p J))
    (C : Laws (directionMap r p J)) (B : Family r k O J) (ℓ : ℕ)
    {l : Filter ℕ} [NeBot l] {R : Plan.Presentation.MatrixData ((concrete k p σ P C).pad B) p}
    {S : ∀ i, ((concrete k p σ P C).pad B i).Points p} {d e : ℕ → ℝ}

theorem ordinary_concrete (hl : l ≤ atTop)
    (hs : ((concrete k p σ P C).presentation B ℓ).Readout R l S d)
    (he : Tendsto e l (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ((concrete k p σ P C).presentation (B.along φ) ℓ).Readout (fun i => R (φ i))
        atTop (fun i => S (φ i)) (d ∘ φ) ∧ Tendsto (e ∘ φ) atTop (𝓝 0) :=
  ordinary_system _ _ _ hl (concrete_split σ P C) hs he

theorem ordinary_pair {f : ℕ → ℝ} (hl : l ≤ atTop)
    (hs : ((concrete k p σ P C).presentation B ℓ).Readout R l S d)
    (he : Tendsto e l (𝓝 0)) (hf : Tendsto f l (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ((concrete k p σ P C).presentation (B.along φ) ℓ).Readout (fun i => R (φ i))
        atTop (fun i => S (φ i)) (d ∘ φ) ∧ Tendsto (e ∘ φ) atTop (𝓝 0) ∧
        Tendsto (f ∘ φ) atTop (𝓝 0) := by
  have hv := he.abs.add hf.abs
  rw [abs_zero,zero_add] at hv
  obtain ⟨φ,hφ,hread,h⟩ := ordinary_concrete σ P C B ℓ hl hs hv
  have hh := h.neg
  rw [neg_zero] at hh
  refine ⟨φ,hφ,hread,?_,?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le hh h
      (fun i => (abs_le.mp (show |e (φ i)| ≤ |e (φ i)| + |f (φ i)| from
        le_add_of_nonneg_right (abs_nonneg _))).1)
      (fun i => (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le hh h
      (fun i => (abs_le.mp (show |f (φ i)| ≤ |e (φ i)| + |f (φ i)| from
        le_add_of_nonneg_left (abs_nonneg _))).1)
      (fun i => (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))

end Concrete
end PZK.Dummy

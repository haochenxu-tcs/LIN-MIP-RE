import Advance.ControlDirect
import Advance.PacketPlayers
import Recovery.Registers

/-! End of the soundness argument for the actual family. A common
period need only be obtained on a further subsequence. The remaining
geometry obligation is stated explicitly. -/
noncomputable section
namespace LinearTest.Recovery
attribute [local irreducible] Hon.System.time Hon.System.span
open Finset Filter Draw Draw.Plan Draw.Plan.Presentation ChartsRecovery Table8 Reduction
open Hon.Generate Hon.FiniteImage Internal
open scoped Classical BigOperators Topology
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000
set_option Elab.async false

variable (W : Universal) (p : ℕ) [Fact p.Prime]
    (R : Lists W p) (C : OuterLists W p) (Z : Relations W p)

theorem control_common {e : ℕ → ℕ}
    {M : MatrixData (experiments W p R C Z ∘ e) p}
    {S : ∀ n, (experiments W p R C Z (e n)).Points p} {d : ℕ → ℝ}
    (hs : ((checks W p R C Z).along e).Readout M atTop S d)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (G : ∀ i, Geometry (S (φ i)))
    {δ B : ℝ} (h2 : (2 : ZMod p) ≠ 0) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hB : 0 ≤ B)
    (hg : FiniteDirectFits ((experiments W p R C Z ∘ e) ∘ φ) layout
      (fun i => S (φ i)) G δ B atTop) :
    Common ((experiments W p R C Z ∘ e) ∘ φ) layout atTop := by
  have hF (i) : (experiments W p R C Z (e (φ i))).Fixed (univ.image Table8.move) :=
    sampler_steps W.H (e (φ i)) (sampling W p R C Z).time
      (Hon.Aux 8 (Keys W) (Labels W p))
  exact point_tables_finite ((experiments W p R C Z ∘ e) ∘ φ) layout (fun i => S (φ i)) G
    le_rfl h2 hδ hδ' hB hF
    (fun i => ((checks W p R C Z).along e).v (φ i))
    (fun i => ((checks W p R C Z).along e).u (φ i))
    (hs.loss.comp hφ.tendsto_atTop) hg

theorem control_decoded (e φ : ℕ → ℕ)
    (h : Common ((experiments W p R C Z ∘ e) ∘ φ) layout atTop) :
    ∀ᶠ i in atTop, (∃ z, Certificate W (e (φ i)) z) ∧ halts (e (φ i)) := by
  have he := common_decode W (fun _ => (sampling W p R C Z).time)
    (Hon.Aux 8 (Keys W) (Labels W p)) (e ∘ φ) (l:=atTop) h
  filter_upwards [he] with i hi
  exact ⟨(witness_iff W _).mp hi.2,hi.2⟩

variable {η : ℝ} (hx : Extraction W p R C Z η)
    (htable : ∀ (e : ℕ → ℕ) (M : MatrixData (experiments W p R C Z ∘ e) p)
      (S : ∀ n, (experiments W p R C Z (e n)).Points p) (d : ℕ → ℝ),
      ((checks W p R C Z).along e).Readout M atTop S d →
      Observed W p R C Z η e S d →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Common ((experiments W p R C Z ∘ e) ∘ φ) layout atTop)

include hx htable

theorem control_uniform :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∀ i, ¬ halts i → Game.value (family W p R C Z i) ≤ s := by
  apply (uniform_gap_iff (family W p R C Z) halts).mpr
  rintro ⟨e,B,hn,hs⟩
  obtain ⟨ψ,M,S,d,_,_,hread,hobs⟩ := hx e B hs
  obtain ⟨φ,_,h⟩ := htable (e ∘ ψ) M S d hread hobs
  obtain ⟨i,hi⟩ := (control_decoded W p R C Z (e ∘ ψ) φ h).exists
  exact hn (ψ (φ i)) hi.2

omit hx htable in
theorem control_gap (h2 : (2 : ZMod p) ≠ 0) (hex : Extraction W p R C Z η)
    (ht : ∀ (e : ℕ → ℕ) (M : MatrixData (experiments W p R C Z ∘ e) p)
      (S : ∀ n, (experiments W p R C Z (e n)).Points p) (d : ℕ → ℝ),
      ((checks W p R C Z).along e).Readout M atTop S d →
      Observed W p R C Z η e S d →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Common ((experiments W p R C Z ∘ e) ∘ φ) layout atTop) :
    GoalGap W p R C Z := by
  obtain ⟨s,h₀,h₁,hn⟩ := control_uniform W p R C Z hex ht
  have hy := fun i => (complete W p R C Z h2 i).2
  refine ⟨s,h₀,h₁,hn,preprocess _ _ (fun i => (complete W p R C Z h2 i).1) hy hn,?_⟩
  intro i
  rw [← witness_iff]
  constructor
  · intro hi
    exact h₁.trans_eq (Game.attained_value (hy i hi)).symm
  · intro hi
    exact by_contra fun hno => (not_lt.mpr (hn i hno)) hi

end LinearTest.Recovery

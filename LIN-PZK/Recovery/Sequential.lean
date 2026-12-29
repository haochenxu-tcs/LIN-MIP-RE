import Recovery.Diagonal
import Recovery.Direct
import Recovery.Registers

/-! If geometry can be built after thinning, there is no need to
transfer an arbitrary chosen subsequence into a fixed ultrafilter. -/
noncomputable section
namespace LinearTest.Recovery
open Filter Finset Draw Draw.Plan Draw.Plan.Presentation Framing ChartsRecovery Table8
open scoped Classical Topology
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 480000

variable {r k L p : ℕ} {O : Type} [Fact p.Prime] {P : ℕ → Plan r k O}
  {D : Presentation P L} {l : Filter ℕ} {V : O → Shape r}

/-- A counterexample survives ordinary diagonal selection preserving any
countable list of additional, preassigned vanishing costs. No further
subsequence of that selection admits the required geometry. -/
def Persists (P : ℕ → Plan r k O) (V : O → Shape r) (S : ∀ i, (P i).Points p)
    (l : Filter ℕ) : Prop :=
  ∀ c : ℕ → ℕ → ℝ, (∀ j, Tendsto (c j) l (𝓝 0)) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ j, Tendsto (c j ∘ φ) atTop (𝓝 0)) ∧
      ∀ ψ : ℕ → ℕ, StrictMono ψ →
        ¬ BudgetAt (P ∘ φ ∘ ψ) V (fun n => S (φ (ψ n))) atTop

theorem no_further [Fintype O]
    (h2 : (2 : ZMod p) ≠ 0) {F : Finset (Fin r → ℤ)} (hF : ∀ i, (P i).Fixed F)
    [NeBot l] (hl : l ≤ atTop) {M : MatrixData P p}
    {S : ∀ i, (P i).Points p} {d b : ℕ → ℝ} (hs : D.Readout M l S d)
    (hb : ∀ i, 0 ≤ b i) (hlim : Tendsto b l (𝓝 0))
    (hg : ∀ i, Tower.GapBound (S i) V (b i))
    (hn : ∀ χ : ℕ → ℕ, StrictMono χ → ¬ Common (P ∘ χ) V atTop) :
    Persists P V S l := by
  intro c hc
  let err := fun i => (S i).error (D.v i) (D.u i)
  let f : ℕ → ℕ → ℝ
    | 0 => b
    | 1 => err
    | j+2 => c j
  have hf : ∀ j, Tendsto (f j) l (𝓝 0) := by
    rintro (_|_|j)
    · exact hlim
    · exact hs.loss
    · exact hc j
  obtain ⟨φ,hφ,h⟩ := diagonal hl f hf
  refine ⟨φ,hφ,fun j => h (j+2),?_⟩
  intro ψ hψ hbud
  let χ := φ ∘ ψ
  have hb' : Tendsto (b ∘ χ) atTop (𝓝 0) := (h 0).comp hψ.tendsto_atTop
  have he' : Tendsto (err ∘ χ) atTop (𝓝 0) := (h 1).comp hψ.tendsto_atTop
  obtain ⟨T,G,A,δ,C,ht,hδ,hδ',hC,hv⟩ :=
    combine_loss (D := D.along χ) (S := fun i => S (χ i)) hbud
      (fun i => hs.positive (χ i)) he' (fun i => hb (χ i)) hb' (fun i => hg (χ i))
  exact hn χ (hφ.comp hψ) (Framing.common (P ∘ χ) V T G A Kazhdan.sl3_property
    le_rfl h2 hδ hδ' hC (fun i => hF (χ i)) (D.along χ).v (D.along χ).u ht hv)

def UniformGuards (D : Presentation P L) (V : O → Shape r) (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (e : ℕ → ℕ) (R : MatrixData (P ∘ e) p) (l : Filter ℕ)
    (S : ∀ i, (P (e i)).Points p) (d : ℕ → ℝ),
    (D.along e).Readout R l S d →
    ∃ b : ℕ → ℝ, (∀ i, 0 ≤ b i) ∧ Tendsto b l (𝓝 0) ∧
      ∀ i, Tower.GapBound (S i) V (b i)

end LinearTest.Recovery

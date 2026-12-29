import Recovery.HonRelations
import UniformProof

/-! # Exact transport of readouts along arbitrary input sequences. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 180000
namespace LinearTest.Hon.System
open Draw Test Words BitGame ChartsRecovery Parity Filter Atom
open scoped Classical Topology
attribute [local irreducible] time

variable {r k p : ℕ} {O J H : Type} [Fintype J] [Fintype H]
  (A : System r k J H) (B : Family r k O J) (ℓ : ℕ) (e : ℕ → ℕ)

theorem emit_reindex (i : ℕ) (c : A.Index) :
    (A.roster B).emit (e i) c = (A.roster (B.along e)).emit i c := by
  rcases c with j|⟨a|u,j,s⟩|w <;> rfl

theorem v_reindex (i : ℕ) :
    ((A.presentation B ℓ).along e).v i = (A.presentation (B.along e) ℓ).v i := by
  funext z
  exact A.emit_reindex B e i (pick (.inl none : A.Index) z)

theorem reindex [Fact p.Prime] {l : Filter ℕ} {d : ℕ → ℝ}
    {R : Plan.Presentation.MatrixData (A.pad B ∘ e) p}
    {S : ∀ i, (A.pad B (e i)).Points p}
    (h : ((A.presentation B ℓ).along e).Readout R l S d) :
    (A.presentation (B.along e) ℓ).Readout R l S d := by
  refine ⟨h.positive,h.dimension,h.decay,h.product,h.offsets,h.signal,?_,?_,?_⟩
  · simpa only [Plan.Presentation.tests,A.v_reindex B ℓ e] using h.allLoss
  · simpa only [A.v_reindex B ℓ e] using h.loss
  · have hv := funext (A.v_reindex B ℓ e)
    have hc := h.comm
    rw [hv] at hc
    exact hc

end LinearTest.Hon.System

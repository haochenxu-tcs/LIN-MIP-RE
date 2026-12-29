import Recovery.FrCosts
import Recovery.FrCoverage
import Recovery.FrUniform
import Recovery.FrSequence

/-! Remove the ambient commutation terms from the budgets on the
unframed charts. All tag, rank and strategy dimensions are unrestricted. -/
noncomputable section
namespace LinearTest.Framing
set_option synthInstance.maxSize 4096
open Draw Draw.Plan Test Words BitGame BitGame.ExternalPorts Equiv ChartsRecovery Filter Finset Hon
open scoped Classical Topology BigOperators
set_option maxHeartbeats 3200000

variable {r k p : ℕ} {O J H : Type} [Fact p.Prime] [Fintype J] [Fintype H]
    (A : Hon.System r k J H) (B : Hon.Family r k O J) (ℓ : ℕ)
    {l : Filter ℕ} {R : Plan.Presentation.MatrixData (A.pad B) p}
    {S : ∀ i, (A.pad B i).Points p} {d : ℕ → ℝ}
    (hs : (A.presentation B ℓ).Readout R l S d)

include hs in
theorem computed (h : A.ExternalSplit) (V : O → Shape r) (σ : J → Shape r)
    (ht : ∀ i j s, V ((A.pad B i).ty (B.e i j,s)) = σ j)
    (hw : ∀ j t, A.Has (.raw (commuteWord (rename chartName (guardWord (σ j) t)) (bitName j))))
    : ∃ c : ℕ → ℝ, (∀ i, 0 ≤ c i) ∧ Tendsto c l (𝓝 0) ∧
        ∀ i, Tower.GapBound (S i) V (c i) := by
  choose b hb hbound using fun a : J × Ground r =>
    uniform_gap A B ℓ hs h a.1 (guardWord (σ a.1) a.2) (hw a.1 a.2)
  let c : ℕ → ℝ := fun i => ∑ a, |b a i|
  have hc' : Tendsto c l (𝓝 0) := by
    simpa only [abs_zero,sum_const_zero] using tendsto_finset_sum univ (fun a _ => (hb a).abs)
  refine ⟨c,fun _ => sum_nonneg (fun _ _ => abs_nonneg _),hc',?_⟩
  intro i
  rintro ⟨q,s⟩ t
  obtain ⟨j,rfl⟩ := (B.e i).surjective q
  rw [ht]
  exact (hbound (j,t) i s).trans ((le_abs_self _).trans
    (single_le_sum (f := fun a => |b a i|) (fun _ _ => abs_nonneg _) (mem_univ (j,t))))

end LinearTest.Framing

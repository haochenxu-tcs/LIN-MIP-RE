import Recovery.Witness
import Recovery.TSL3

/-! A solution of the integer gate system, as a statement about an
actual family of strategies. All open assumptions are explicit. -/
noncomputable section
namespace LinearTest.Recovery
open Finset Filter Draw Draw.Plan Draw.Plan.Presentation ChartsRecovery Table8 Reduction PolyGate
open scoped BigOperators Classical Matrix Topology
set_option maxHeartbeats 2400000

def Certificate (W : Universal) (i : ℕ) (z : Wire W.H → ℤ) : Prop :=
  Registers.Solves (zeroGates W.H) (fun j => (z j : ℚ)) ∧ z (code W.H) = (i : ℤ)

theorem witness_iff (W : Universal) (i : ℕ) :
    halts i ↔ ∃ z, Certificate W i z := by
  rw [polynomial_iff,zeroGates_iff]
  constructor
  · rintro ⟨x,hx,hc,hi⟩
    choose z hz using hi
    refine ⟨z,?_,?_⟩
    · rw [funext hz] at hx
      exact hx
    · rw [hz] at hc
      exact_mod_cast hc
  · rintro ⟨z,hz,hc⟩
    refine ⟨_,hz,?_,fun j => ⟨z j,rfl⟩⟩
    rw [hc]
    simp

theorem strategy_witness (W : Universal) {L p : ℕ} [Fact p.Prime] (t : ℕ → ℕ)
    (U : Type) [Fintype U] (D : Presentation (machineFamily W.H t U) L) [Fintype D.K]
    (h2 : (2 : ZMod p) ≠ 0) (hL : Draw.width (univ.image Table8.move) ≤ L)
    {E : Internal.Equations D.K} (he : covered D E)
    (hg : RelativeT.Property (Internal.Presented E) ⊤)
    (ha : Approximate D p) (hl : Local D layout p)
    (e : ℕ → ℕ) (B : ∀ i, Game.Strategy (D.verifier p (e i)))
    (hs : Tendsto (fun i => 1 - Game.score (B i)) atTop (𝓝 0)) :
    ∃ F : Ultrafilter ℕ, (F : Filter ℕ) ≤ atTop ∧
      Common (machineFamily W.H t U ∘ e) layout (F : Filter ℕ) ∧
      (∀ᶠ i in (F : Filter ℕ), (∃ z, Certificate W (e i) z) ∧ halts (e i)) := by
  obtain ⟨F,hF,h⟩ := recover D Kazhdan.sl3_property h2
    (fun i => sampler_steps W.H i (t i) U) hL he hg ha layout hl e B hs
  refine ⟨F,hF,h,?_⟩
  filter_upwards [common_decode W t U e h] with i hi
  exact ⟨(witness_iff W _).mp hi.2,hi.2⟩

end LinearTest.Recovery

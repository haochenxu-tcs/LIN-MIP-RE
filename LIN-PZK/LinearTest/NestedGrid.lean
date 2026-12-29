import LinearTest.NestedChecks
import LinearTest.HonestGateComplete

/-!
# Grid-valued honest checks for every active nested circuit

The outer register system and every inner gate, including the correction
tables for products, use the same enlarged period. The active circuit
is selected by the computed outer reports at each actual pair of roots.
-/

noncomputable section
namespace LinearTest.NestedGate

open Valuation InnerReadout
open HonestGate (reports wire GridTests gridTests)

/-- Grid witnesses for the very same inner tables and reports that meet
the sharing and conditional error requirements. -/
def ReadyGrid (L : ℕ) [NeZero L] (wi wd : ℝ) (a : ℚ) (U : Inner L) : Prop :=
  Ready L wi wd a U ∧ ∀ p, GridTests
    (Registers.compile (circuit ((reports L wi wd).sum p) ((reports L wi wd).step p.1)))
    .unit (U p)

/-- Bounds and the common denominator give grid tests for every inner
circuit, including the active gate choices at p. -/
theorem grid_of_valid {L : ℕ} [NeZero L] {B : Reports L} {r : Pair L → Physical}
    (hv : ∀ p, Valid B r p) (hu : ∀ p, r p .unit = 1)
    (hb : ∀ p j, |r p j| ≤ 2) (hf : ∀ p j, Frequency L ((r p j : ℝ) / 1024))
    (p : Pair L) :
    GridTests (Registers.compile (circuit (B.sum p) (B.step p.1))) .unit (rounded r p) := by
  have h : ∀ j, |(r p j : ℝ)| ≤ 4 := by
    intro j
    exact_mod_cast (hb p j).trans (by norm_num : (2 : ℚ) ≤ 4)
  exact gridTests (hv p).2.2 (hu p) h (hf p)

variable {I : Type} [Fintype I] {M : ℕ}

/-- Common inner assignment with explicit grid witnesses at all roots.
The common rational root and scale are fixed before the root pair varies. -/
theorem honest_grid [NeZero M] {wi : I → ℝ} {wd : ℝ}
    (hwi : ∀ i, Frequency M (wi i)) (hwd : Frequency M wd) (hd : wd ≠ 0)
    (hbi : ∀ i, |wi i| ≤ 1/2) (hbd : |wd| ≤ 1/2)
    (hk : ∀ i, ∃ k : ℤ, wi i / wd = (k : ℝ)) :
    ∃ (L : ℕ) (_ : NeZero L), 1024 ∣ L ∧ M ∣ L ∧
      ∃ (a : ℚ) (U : I → Inner L), 0 < 2 - a*a ∧ 2 - a*a < 1 ∧
      ∀ i, ReadyGrid L (wi i) wd a (U i) := by
  obtain ⟨L,hL,hu,hm,a,r,hδ,hδ1,he⟩ := physical_tables hwi hwd hd hbi hbd hk
  refine ⟨L,hL,hu,hm,a,fun i => rounded (r i),hδ,hδ1,fun i => ?_⟩
  obtain ⟨⟨hsh⟩,hv,hb,hf,hw⟩ := he i
  refine ⟨?_,grid_of_valid hv (fun p => (hw p).1) hb hf⟩
  refine ⟨HonestGate.rounding (frequency_multiple hm (hwi i)) (frequency_multiple hm hwd),
    ⟨sharing_rounded hsh⟩, checks_of_valid hv (fun p => (hw p).1) hb hf, fun p => ?_⟩
  simp only [rounded, (hw p).1, (hw p).2.1, (hw p).2.2, Rat.cast_one, and_self]

/-- Joint grid-valued version of B.2 and C.2, uniformly over all designated
ports. The output period is divisible by any prescribed positive M. -/
theorem full_grid {α : Type} [Fintype α] {r : α → ℚ}
    {C : List (Registers.Gate α)} {u d : α} {j : I → α}
    (hs : Registers.Solves C r) (hu : r u = 1) (hb : ∀ i, |r i| ≤ 4) (hd : r d ≠ 0)
    (hk : ∀ i, ∃ k : ℤ, r (j i) / r d = (k : ℚ)) (hM : 0 < M) :
    ∃ (L : ℕ) (_ : NeZero L), 1024 ∣ L ∧ M ∣ L ∧
      (∀ i, Frequency L ((r i : ℝ) / 1024)) ∧
      GridTests C u (fun i => wire L ((r i : ℝ) / 1024)) ∧
      ∃ (a : ℚ) (U : I → Inner L), 0 < 2 - a*a ∧ 2 - a*a < 1 ∧
      ∀ i, ReadyGrid L ((r (j i) : ℝ) / 1024) ((r d : ℝ) / 1024) a (U i) := by
  obtain ⟨T,hT,hm,hf⟩ := finite_period hM (fun i => r i / 1024)
  letI : NeZero T := ⟨hT.ne'⟩
  have hw (i : α) : Frequency T ((r i : ℝ) / 1024) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using hf i
  have hr (i : α) : |(r i : ℝ)| ≤ 4 := by exact_mod_cast hb i
  have hbound (i : α) : |(r i : ℝ) / 1024| ≤ 1/2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1024)]
    linarith only [hr i]
  have hne : (r d : ℝ) / 1024 ≠ 0 :=
    div_ne_zero (Rat.cast_ne_zero.mpr hd) (by norm_num)
  have hint (i : I) : ∃ k : ℤ, ((r (j i) : ℝ) / 1024) / ((r d : ℝ) / 1024) = (k : ℝ) := by
    obtain ⟨k,hk'⟩ := hk i
    refine ⟨k, ?_⟩
    rw [div_div_div_cancel_right₀ (by norm_num : (1024 : ℝ) ≠ 0)]
    exact_mod_cast hk'
  obtain ⟨L,hL,h0,h,a,U,hδ,hδ1,hU⟩ := honest_grid (fun i => hw (j i))
    (hw d) hne (fun i => hbound (j i)) (hbound d) hint
  have hf' (i : α) := frequency_multiple h (hw i)
  exact ⟨L,hL,h0,hm.trans h,hf',gridTests hs hu hr hf',a,U,hδ,hδ1,hU⟩

end LinearTest.NestedGate

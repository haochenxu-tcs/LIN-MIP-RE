import LinearTest.NestedHonest
import LinearTest.HonestGate

/-!
# Nested honest checks on one period

The complete input here is a bounded physical rational gate assignment
and integrality at the designated ports. The conclusion includes the
actual comparisons of the rounded probes, with zero failure for every
outer gate and for every active inner gate at every outer root.
-/

noncomputable section
namespace LinearTest.NestedGate

open Valuation InnerReadout
open HonestGate (reports wire)

/-- Read the carry guards from the same outer wires as the gate system.
All designated circuits share one unscaled root and one inner scale. -/
def Ready (L : ℕ) [NeZero L] (wi wd : ℝ) (a : ℚ) (U : Inner L) : Prop :=
  Carry.Rounding (reports L wi wd)
    (wire L wi).b (wire L wd).b (wire L wi).a (wire L wd).a ∧
  Nonempty (Sharing U) ∧ Checks (reports L wi wd) U (fun _ => 0) ∧
  (∀ p, U p .unit = wire L (1 / 1024) ∧ U p .root = wire L ((a : ℝ) / 1024) ∧
    U p .scale = wire L (((2 - a * a : ℚ) : ℝ) / 1024))

theorem checks_of_valid {L : ℕ} [NeZero L] {B : Reports L} {r : Pair L → Physical}
    (hv : ∀ p, Valid B r p) (hu : ∀ p, r p .unit = 1)
    (hb : ∀ p j, |r p j| ≤ 2) (hf : ∀ p j, Frequency L ((r p j : ℝ) / 1024)) :
    Checks B (rounded r) (fun _ => 0) := by
  refine ⟨fun _ => le_rfl, by simp only [Finset.sum_const_zero]; positivity, fun p _ => ?_⟩
  have h : ∀ j, |(r p j : ℝ)| ≤ 4 := by
    intro j
    exact_mod_cast (hb p j).trans (by norm_num : (2 : ℚ) ≤ 4)
  have ht := HonestGate.tests (hv p).2.2 (hu p) h (hf p)
  exact ⟨ht.wire, ht.unit, ht.gate⟩

variable {I : Type} [Fintype I] {M : ℕ}

/-- No assumption on the inner probes or on the reported carries. -/
theorem honest_checks [NeZero M] {wi : I → ℝ} {wd : ℝ}
    (hwi : ∀ i, Frequency M (wi i)) (hwd : Frequency M wd) (hd : wd ≠ 0)
    (hbi : ∀ i, |wi i| ≤ 1/2) (hbd : |wd| ≤ 1/2)
    (hk : ∀ i, ∃ k : ℤ, wi i / wd = (k : ℝ)) :
    ∃ (L : ℕ) (_ : NeZero L), 1024 ∣ L ∧ M ∣ L ∧
      ∃ (a : ℚ) (U : I → Inner L), 0 < 2 - a*a ∧ 2 - a*a < 1 ∧
      ∀ i, Ready L (wi i) wd a (U i) := by
  obtain ⟨L,hL,hu,hm,a,r,hδ,hδ1,he⟩ := physical_tables hwi hwd hd hbi hbd hk
  refine ⟨L,hL,hu,hm,a,fun i => rounded (r i),hδ,hδ1,fun i => ?_⟩
  obtain ⟨⟨hsh⟩,hv,hb,hf,hw⟩ := he i
  refine ⟨HonestGate.rounding (frequency_multiple hm (hwi i)) (frequency_multiple hm hwd),
    ⟨sharing_rounded hsh⟩, checks_of_valid hv (fun p => (hw p).1) hb hf, fun p => ?_⟩
  simp only [rounded, (hw p).1, (hw p).2.1, (hw p).2.2, Rat.cast_one, and_self]

/-- B.2 and C.2 together on a common period divisible by any prescribed
positive outer period. The assignment may have repeated designated
ports and any finite number of gates. -/
theorem full_honest {α : Type} [Fintype α] {r : α → ℚ}
    {C : List (Registers.Gate α)} {u d : α} {j : I → α}
    (hs : Registers.Solves C r) (hu : r u = 1) (hb : ∀ i, |r i| ≤ 4) (hd : r d ≠ 0)
    (hk : ∀ i, ∃ k : ℤ, r (j i) / r d = (k : ℚ)) (hM : 0 < M) :
    ∃ (L : ℕ) (_ : NeZero L), 1024 ∣ L ∧ M ∣ L ∧
      (∀ i, Frequency L ((r i : ℝ) / 1024)) ∧
      GateFit.Tests 0 C u (fun i => wire L ((r i : ℝ) / 1024)) ∧
      ∃ (a : ℚ) (U : I → Inner L), 0 < 2 - a*a ∧ 2 - a*a < 1 ∧
      ∀ i, Ready L ((r (j i) : ℝ) / 1024) ((r d : ℝ) / 1024) a (U i) := by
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
  obtain ⟨L,hL,h0,h,a,U,hδ,hδ1,hU⟩ := honest_checks (fun i => hw (j i))
    (hw d) hne (fun i => hbound (j i)) (hbound d) hint
  have hf' (i : α) := frequency_multiple h (hw i)
  exact ⟨L,hL,h0,hm.trans h,hf',HonestGate.tests hs hu hr hf',a,U,hδ,hδ1,hU⟩

end LinearTest.NestedGate

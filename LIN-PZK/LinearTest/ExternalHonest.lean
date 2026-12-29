import LinearTest.ExternalFit
import LinearTest.HonestGateWire

/-!
# Honest external tests on the arithmetic wires (P F.1(i))

The same finite colors work for every choice of external base point.
Only F and B are translated. The twist has no external dependence, and
the two arithmetic comparisons use the first probes of the gate wires.
-/

noncomputable section
namespace LinearTest.ExternalHonest

open Finset Coefficient Probe
open ExternalFit (Tests labelOffset)
open scoped BigOperators Classical

variable {L M E : ℕ} [NeZero L] [NeZero M] {d y : ℝ}

/-- The coarse positions seen at the offsets of s. -/
def labels (s : ZMod L) (a : ZMod L) : ℝ := coarse (s + a)

/-- Every position is reported in the specified nine-element alphabet. -/
theorem labels_valid (s a : ZMod L) :
    ∃ k : ℤ, 0 ≤ k ∧ k ≤ 8 ∧ labels s a = (k : ℝ) / 8 :=
  coarse_valid (s + a)

theorem labels_range (s a : ZMod L) : labels s a ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨k, hk, hl, he⟩ := labels_valid s a
  have h0 : 0 ≤ (k : ℝ) := by exact_mod_cast hk
  have h1 : (k : ℝ) ≤ 8 := by exact_mod_cast hl
  rw [he, Set.mem_Icc]
  constructor <;> linarith only [h0, h1]

/-- The translated phase triples, with each coordinate read at its own argument. -/
def F (M : ℕ) (d : ℝ) (s a : ZMod L) : ZMod M → ℝ := color d (s + a)

omit [NeZero L] [NeZero M] in
theorem F_grid (d : ℝ) (s a : ZMod L) (t : ZMod M) : OnGrid (F M d s a t) :=
  bin_grid _

omit [NeZero L] [NeZero M] in
theorem translated_eq (d : ℝ) (s : ZMod L) :
    ExternalFit.T (F M d s) (probe ((L : ℝ) * d)) (labelOffset (labels s)) =
      translated d s := by
  funext a t
  simp only [ExternalFit.T, F, labelOffset, labels, translated, offset, add_zero]

private theorem no_failures {X Y : Type} [Fintype X] [Fintype Y] (P : X → Y → Prop)
    (h : ∀ x y, P x y) : (𝔼 x, 𝔼 y, bad (P x y)) ≤ 0 := by
  simp [bad, h]

/-- The honest assignment, using the actual integer instructions for B.
This is a construction of the measured data and their error certificates
for every base s, at any common internal period for d. -/
def testsAt (hL : 1 < L) (hE : E < L) (hy : y = E * d) (hd : 0 < d)
    (hs : (L : ℝ) * d < 1/500) (hf : Valuation.Frequency M d) (s : ZMod L) :
    Tests L E 0 (HonestGate.wire M d).W.f (HonestGate.wire M y).W.f := by
  have hb : (L : ℝ) * |d| < 1/500 := by rwa [abs_of_pos hd]
  have H := honest_coefficient hL hE hf hb hy
  have hF := H.2.2.1
  have hZ := H.2.2.2.1
  have hT := H.2.2.2.2
  let Z : ZMod M → ℝ := probe ((L : ℝ) * d)
  refine ⟨F M d s, F M d s, F M d s, Z, Z, Z, labelOffset (labels s),
    ExternalFit.offset_bound _ (labels_range s), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold tripleFailure
    have h (a : ZMod L) (t u : ZMod M) :
        Near (10 * delta) (F M d s a (t + u) - F M d s a t - F M d s a u) :=
      hF (s + a) t u
    simp [bad, h]
  · exact no_failures _ (fun t u => hF (s + 0) t u)
  · exact no_failures _ (fun t u => hZ t u)
  · rw [ExternalFit.SumCheck, translated_eq]
    exact no_failures _ (fun p t => (hT s p.1 p.2 t).1)
  · rw [ExternalFit.ShiftCheck, translated_eq]
    exact no_failures _ (fun a t => (hT s a 0 t).2.1)
  · rw [ExternalFit.ShiftCheck, translated_eq]
    exact no_failures _ (fun a t => (hT s a 0 t).2.2.1)
  · rw [ExternalFit.RangeCheck, translated_eq]
    exact no_failures _ (fun a t => (hT s a 0 t).2.2.2)

/-- The two honest wires at any admissible scale have a zero-failure
extension to the external coefficient tests. -/
theorem completeness (hL : 1 < L) (hE : E < L) (hy : y = E * d) (hd : 0 < d)
    (hs : (L : ℝ) * d < 1/500) (hf : Valuation.Frequency M d) :
    Nonempty (Tests L E 0 (HonestGate.wire M d).W.f (HonestGate.wire M y).W.f) :=
  ⟨testsAt hL hE hy hd hs hf 0⟩

end LinearTest.ExternalHonest

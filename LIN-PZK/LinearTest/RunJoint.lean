import LinearTest.RunNested
import LinearTest.RunExternal

/-! # One finite Boolean experiment for P §§6, B, C and F
A single period M applies to all eight internal coordinates. The external
base and both offsets have period L. Each check uses the same outer root.
Requiring their conjunction is equivalent to zero error in every check.
For the soundness estimate the probability of a failed conjunction
dominates each individual failure probability.
-/
namespace LinearTest.Run
open Arithmetic Finset
open scoped BigOperators

abbrev Sample (L M : ℕ) := (ZMod L × Run.Pair L) × Root M M × Root M M

variable {k M L : ℕ} [NeZero M] [NeZero L]

structure Tables (H : PolyGate.Poly k) (L M : ℕ) [NeZero M] where
  P : Reg H → Register M
  Q : Fin (Circuit H).length → Corr M
  inner : ∀ i, Nested (P (.old i)) (P .scale)
  ext : External L M

variable {H : PolyGate.Poly k} (D : Tables H L M) (E : ℕ)

abbrev outer (z : Root M M) := check .unit D.P (Circuit H) D.Q z

abbrev inside (i : PolyGate.Wire H) (z : Run.Pair M) : Root M M → Bool :=
  nestedTest (D.inner i) z

abbrev outside (s : ZMod L) : Root L M → Bool :=
  offsetTest (D.ext.atBase s) (D.P .scale).W (D.P (.old (PolyGate.code H))).W E

def accept (z : Sample L M) : Bool :=
  allB [outer D z.2.1,decide (∀ i, inside D i z.2.1.1 z.2.2 = true),
    outside D E z.1.1 (z.1.2,z.2.1.2)]

noncomputable section
variable {ξ : ℝ}

theorem outer_rate (h : rate (accept D E) ≤ ξ) : rate (outer D) ≤ ξ := by
  refine proj_left (proj_right h (fun p => outer D p.1) ?_) _ ?_
  · intro x y he
    exact allB_spec he (by simp)
  · exact fun _ _ he => he

theorem inside_rate (h : rate (accept D E) ≤ ξ) (i : PolyGate.Wire H) :
    (𝔼 z, rate (inside D i z)) ≤ ξ := by
  have hb := subrate (d := fun z => inside D i z.2.1.1 z.2.2) h (by
    intro z he
    have ha : decide (∀ j, inside D j z.2.1.1 z.2.2 = true) = true := allB_spec he (by simp)
    exact of_decide_eq_true ha i)
  simpa only [rate,mean_pair,Fintype.expect_const] using hb

theorem outside_rate (h : rate (accept D E) ≤ ξ) :
    (𝔼 s, rate (outside D E s)) ≤ ξ := by
  have hb := subrate (d := fun z => outside D E z.1.1 (z.1.2,z.2.1.2)) h (by
    intro z he
    exact allB_spec he (by simp))
  simpa only [rate,mean_pair,Fintype.expect_const] using hb

set_option maxHeartbeats 700000 in
theorem measurements (h : rate (accept D E) ≤ ξ) (hs : ξ < 1) :
    Measurements H 1 L E ξ (fun i => (D.P i).read) := by
  obtain ⟨hw,hu,hg⟩ := check_tests (M := M) (α := Reg H) (ξ := ξ) .unit D.P (Circuit H) D.Q (outer_rate D E h) hs
  exact ⟨(rate_nn _).trans h,hw,hu,hg,
    fun i => inner_rates (D.inner i) (inside_rate D E h i),
    choose_base D.ext (D.P .scale).W (D.P (.old (PolyGate.code H))).W E (outside_rate D E h)⟩

theorem decode (hL : 1 < L) (hE : E < L) (h : rate (accept D E) ≤ 1 / 10^22) :
    ∃ y, PolyGate.eval H E 0 y = 0 :=
  (measurements D E h (by norm_num)).decode hL hE (by norm_num) (by norm_num)

end
end LinearTest.Run

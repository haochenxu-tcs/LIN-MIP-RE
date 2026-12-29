import LinearTest.GateCompare

/-!
# One decoded register in §B

Only the reported real bins and the real representatives of the circular
observations are data. All characters are selected by Fourier maximization.
The equations for the fitted chart frequencies follow from the measured
three-factor circular comparisons.
-/
noncomputable section
namespace LinearTest.GateFit
open Finset Fourier Probe
open Product (Phase)
open Valuation (Charts Reports)
open Coefficient (Near delta)
open scoped BigOperators Classical

structure Triple (M : ℕ) where
  f : ZMod M → ℝ
  g : ZMod M → ℝ
  h : ZMod M → ℝ

variable {M : ℕ} [NeZero M] {ξ : ℝ}

def Triple.χ (T : Triple M) : AddChar (ZMod M) ℂ :=
  (maximizing (phase ∘ T.h)).choose

theorem Triple.max (T : Triple M) (ψ : AddChar (ZMod M) ℂ) :
    ‖coeff (phase ∘ T.h) ψ‖ ≤ ‖coeff (phase ∘ T.h) T.χ‖ :=
  (maximizing (phase ∘ T.h)).choose_spec ψ

abbrev Table (M : ℕ) := ZMod M → Triple M

def read (T : Table M) (b : ZMod M → ℝ) : ZMod M → ℝ :=
  fun n => readout (T n).χ (b n)

def TripleTest (ξ : ℝ) (T : Table M) : Prop :=
  tripleFailure (fun n => (T n).f) (fun n => (T n).g) (fun n => (T n).h) ≤ ξ

structure ChartTest (ξ : ℝ) (T : Table M) (b : ZMod M → ℝ) : Prop where
  triple : TripleTest ξ T
  derivative : (𝔼 n, 𝔼 t, bad (Near (10 * delta) ((T n).f (t + 1) - (T n).f t - b n))) ≤ ξ
  range : ∀ n, |b n| ≤ 1 / 2

theorem TripleTest.fit {T : Table M} (ht : TripleTest ξ T) (v : ZMod M → ℝ)
    (hv : ∀ n, (T n).χ 1 = phase (v n)) :
    Fit ξ (fun n => (T n).f) v := by
  obtain ⟨γ,hγ,he⟩ := fit_rounded (fun n => (T n).f) (fun n => (T n).g)
    (fun n => (T n).h) ht (fun n => (T n).χ) (fun n => (T n).max)
  exact ⟨γ, fun n => (T n).χ, hγ, hv, he⟩

variable {T : Table M} {b : ZMod M → ℝ}

theorem ChartTest.fit (ht : ChartTest ξ T b) :
    Fit ξ (fun n => (T n).f) (read T b) :=
  ht.triple.fit _ fun n => by rw [slope_one, read, readout, Lift.phase_nearest]

theorem ChartTest.outliers (ht : ChartTest ξ T b) :
    (failures (Carry.Near (read T b) b) : ℝ) ≤ 1600 * (q ξ)^2 * M :=
  (chart_decode (fun n => (T n).f) (fun n => (T n).g) (fun n => (T n).h) b
    (fun n => (T n).χ) (fun n => (T n).max) ht.triple ht.derivative ht.range).2.2.2.2

structure Wire (M : ℕ) where
  W : Triple M
  a : ℝ
  B : Charts M (Triple M)
  b : Charts M ℝ

def Wire.w (P : Wire M) := readout P.W.χ P.a

def Wire.s (P : Wire M) : Charts M ℝ :=
  ⟨read P.B.x P.b.x, read P.B.y P.b.y, read P.B.s P.b.s⟩

structure WireTest (ξ : ℝ) (P : Wire M) : Prop where
  triple : (𝔼 t, 𝔼 v, bad (Near (10 * delta) (P.W.h (t + v) - P.W.f t - P.W.g v))) ≤ ξ
  derivative : (𝔼 t, bad (Near (10 * delta) (P.W.f (t + 1) - P.W.f t - P.a))) ≤ ξ
  range : |P.a| ≤ 1 / 220
  X : ChartTest ξ P.B.x P.b.x
  Y : ChartTest ξ P.B.y P.b.y
  S : ChartTest ξ P.B.s P.b.s
  sum : (𝔼 p : ZMod M × ZMod M, 𝔼 t, bad (Near (10 * delta)
    ((P.B.s (p.1+p.2)).f t - (P.B.x p.1).f t - (P.B.y p.2).f t))) ≤ ξ
  step : (𝔼 n, 𝔼 t, bad (Near (10 * delta)
    ((P.B.x (n+1)).f t - (P.B.x n).f t - P.W.f t))) ≤ ξ

variable {P : Wire M}

theorem WireTest.fit (h : WireTest ξ P) (hq : q ξ ≤ 1 / 10^6) :
    ScalarFit ξ P.W.f P.w :=
  scalar_fit_of_tests _ _ _ _ _ P.W.max h.triple h.derivative h.range hq

theorem WireTest.lift (h : WireTest ξ P) : ∀ n, |P.s.x n| ≤ 1 :=
  fun n => Lift.nearest_bounded (h.X.range n)

theorem reverse_mod {a b c : ℝ} (h : ((a - b - c : ℝ) : Phase) = 0) :
    ((b + c - a : ℝ) : Phase) = 0 := by
  rw [show b + c - a = -(a - b - c) by ring, AddCircle.coe_neg, h, neg_zero]

theorem WireTest.estimates (h : WireTest ξ P) (hq : q ξ ≤ 1 / 10^6) :
    Carry.Estimates (q ξ) P.w P.a P.s P.b := by
  have hs := scalar_decode _ _ _ _ _ P.W.max h.triple h.derivative h.range hq
  refine ⟨h.X.outliers,h.Y.outliers,h.S.outliers,hs.2.2.2.1,?_,?_⟩
  · have he := three h.S.fit.sum h.X.fit.left h.Y.fit.right h.sum
      (Carry.SumFreq P.s) (fun _ ht => reverse_mod ht)
    simpa only [Fintype.card_prod, ZMod.card, Nat.cast_mul, sq (M : ℝ)] using he
  · have he := three h.X.fit.step h.X.fit (scalar_const (h.fit hq)) h.step
      (Carry.StepFreq P.s P.w) (fun _ ht => reverse_mod ht)
    simpa only [ZMod.card] using he


omit [NeZero M] in
theorem round_bounds {x y z : ℝ} {k : ℤ} (hx : |x| ≤ 1/2) (hy : |y| ≤ 1/2)
    (hz : |z| ≤ 1/2) (hr : Carry.Rounded (x+y-z) k) : -2 ≤ k ∧ k ≤ 2 := by
  have hh : (-2 : ℝ) ≤ k ∧ (k : ℝ) ≤ 2 := by
    obtain ⟨a,b⟩ := abs_le.mp hx
    obtain ⟨c,d⟩ := abs_le.mp hy
    obtain ⟨e,f⟩ := abs_le.mp hz
    obtain ⟨g,h⟩ := abs_le.mp hr
    constructor <;> linarith
  exact_mod_cast hh

theorem WireTest.inRange {R : Wire M} {B : Reports M}
    (h : WireTest ξ P) (h' : WireTest ξ R) (hr : Carry.Rounding B P.b R.b P.a R.a)
    (p : ZMod M × ZMod M) : InRange (B.sum p) ∧ InRange (B.step p.1) := by
  have a := round_bounds (h.X.range _) (h.Y.range _) (h.S.range _) (hr.sumLeft p)
  have b := round_bounds (h'.X.range _) (h'.Y.range _) (h'.S.range _) (hr.sumRight p)
  have c := round_bounds (h.X.range _) (h.range.trans (by norm_num : (1:ℝ)/220 ≤ 1/2))
    (h.X.range _) (hr.stepLeft p.1)
  have d := round_bounds (h'.X.range _) (h'.range.trans (by norm_num : (1:ℝ)/220 ≤ 1/2))
    (h'.X.range _) (hr.stepRight p.1)
  exact ⟨⟨a.1,a.2,b⟩,⟨c.1,c.2,d⟩⟩

structure UnitTest (ξ : ℝ) (P : Wire M) : Prop where
  lower : 1 / 1500 ≤ P.a
  upper : P.a ≤ 1 / 700
  power : (𝔼 t, bad (((1024 * P.W.f t : ℝ) : Phase) = 0)) ≤ ξ

theorem WireTest.physical (h : WireTest ξ P) (hq : q ξ ≤ 1 / 10^6) (hu : UnitTest ξ P) :
    P.w = 1 / 1024 :=
  (scalar_decode _ _ _ _ _ P.W.max h.triple h.derivative h.range hq).2.2.2.2.2
    hu.lower hu.upper hu.power

theorem Wire.rational (P : Wire M) : ∃ r : ℚ, (r : ℝ) = 1024 * P.w := by
  obtain ⟨k,hk⟩ := readout_frequency P.W.χ P.a
  have hm : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  refine ⟨1024 * (k : ℚ) / M, ?_⟩
  push_cast
  rw [div_eq_iff hm, ← hk, Wire.w]
  ring

end LinearTest.GateFit

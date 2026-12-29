import LinearTest.GateWire
import LinearTest.Registers

/-!
# Rational solutions from the measured tests in §B

The only numerical assumptions are the listed rounded tests on real
representatives, bin ranges, the nearest-integer instructions, and the
common bound on their failure probabilities. A single readout serves
all occurrences of a register, including repeated gate ports.
-/
noncomputable section
namespace LinearTest.GateFit
open Finset Fourier Probe
open Product (Phase)
open Valuation (Charts Reports)
open Registers (Gate)
open Coefficient (Near delta)
open scoped BigOperators Classical

variable {M : ℕ} [NeZero M] {ξ : ℝ}

def freq (T : Table M) (n : ZMod M) := slope (T n).χ

def frequencies (Q : Charts M (Triple M)) : Charts M Phase :=
  ⟨fun n => (freq Q.x n : Phase), fun n => (freq Q.y n : Phase),
    fun n => (freq Q.s n : Phase)⟩

theorem TripleTest.frequency {T : Table M} (ht : TripleTest ξ T) :
    Fit ξ (fun n => (T n).f) (freq T) :=
  ht.fit _ fun _ => slope_one _

/-- The raw product comparisons. In particular, the measured exponents
are computed from the reported real bins, before Fourier decoding. -/
structure ProductTest (ξ : ℝ) (U I J H : Wire M) (B : Reports M)
    (Q : Charts M (Triple M)) : Prop where
  X : TripleTest ξ Q.x
  Y : TripleTest ξ Q.y
  S : TripleTest ξ Q.s
  rounded : Carry.Rounding B U.b I.b U.a I.a
  sum : (𝔼 p : ZMod M × ZMod M, 𝔼 t, bad (Near (10 * delta)
    ((Q.s (p.1+p.2)).f t - (Q.x p.1).f t - (Q.y p.2).f t -
      (-((B.sum p).1 : ℝ) * H.W.f t + ((B.sum p).2 : ℝ) * J.W.f t)))) ≤ ξ
  step : (𝔼 n, 𝔼 t, bad (Near (10 * delta)
    ((Q.x (n+1)).f t - (Q.x n).f t -
      (-((B.step n).1 : ℝ) * H.W.f t + ((B.step n).2 : ℝ) * J.W.f t)))) ≤ ξ
  angle : (𝔼 n, 𝔼 t, bad (Near (1/40) ((Q.x n).f (t+1) - (Q.x n).f t))) ≤ ξ

variable {U I J H : Wire M} {B : Reports M} {Q : Charts M (Triple M)}

theorem ProductTest.sumBound (ht : ProductTest ξ U I J H B Q)
    (hU : WireTest ξ U) (hi : WireTest ξ I) (hj : WireTest ξ J) (hh : WireTest ξ H)
    (hq : q ξ ≤ 1 / 10^6) :
    (failures (Carry.FittedSum B H.w J.w (frequencies Q)) : ℝ) ≤
      200 * (q ξ)^2 * (M : ℝ)^2 := by
  have he := seven ht.S.frequency.sum ht.X.frequency.left ht.Y.frequency.right
    (hh.fit hq) (hj.fit hq) B.sum (fun p => (hU.inRange hi ht.rounded p).1) ht.sum
    (Carry.FittedSum B H.w J.w (frequencies Q)) (fun p hp => by
      rw [AddCircle.coe_sub, AddCircle.coe_sub, AddCircle.coe_sub] at hp
      exact sub_eq_zero.mp hp)
  simpa only [Fintype.card_prod, ZMod.card, Nat.cast_mul, sq (M : ℝ)] using he

theorem ProductTest.stepBound (ht : ProductTest ξ U I J H B Q)
    (hU : WireTest ξ U) (hi : WireTest ξ I) (hj : WireTest ξ J) (hh : WireTest ξ H)
    (hq : q ξ ≤ 1 / 10^6) :
    (failures (Carry.FittedStep B H.w J.w (frequencies Q)) : ℝ) ≤
      200 * (q ξ)^2 * M := by
  have he := seven ht.X.frequency.step ht.X.frequency Fit.zero
    (hh.fit hq) (hj.fit hq) B.step (fun n => (hU.inRange hi ht.rounded (n,0)).2)
    (by simpa only [sub_zero] using ht.step)
    (Carry.FittedStep B H.w J.w (frequencies Q)) (fun n hn => by
      rw [sub_zero, AddCircle.coe_sub, AddCircle.coe_sub] at hn
      exact sub_eq_zero.mp hn)
  simpa only [ZMod.card] using he

/-- H.2(ii) with the same lifts used in the rational assignment. -/
theorem ProductTest.trueBounds (ht : ProductTest ξ U I J H B Q)
    (hU : WireTest ξ U) (hi : WireTest ξ I) (hj : WireTest ξ J) (hh : WireTest ξ H)
    (hq : q ξ ≤ 1 / 10^6) :
    (failures (Product.SumRow H.w J.w (frequencies Q) U.s I.s) : ℝ) ≤
      11000 * (q ξ)^2 * (M : ℝ)^2 ∧
    (failures (Product.StepRow H.w J.w U.w I.w (frequencies Q) U.s I.s) : ℝ) ≤
      7500 * (q ξ)^2 * M :=
  Carry.true_carry_bounds (hU.estimates hq) (hi.estimates hq) hq ht.rounded
    (ht.sumBound hU hi hj hh hq) (ht.stepBound hU hi hj hh hq)

/-- B.2 for one product. No carry, mean or frequency error bound is assumed. -/
theorem ProductTest.identity (ht : ProductTest ξ U I J H B Q)
    (hU : WireTest ξ U) (hi : WireTest ξ I) (hj : WireTest ξ J) (hh : WireTest ξ H)
    (hξ : 0 ≤ ξ) (hq : q ξ ≤ 1 / 10^6) :
    H.w * U.w = I.w * J.w := by
  have he (n : ZMod M) : (Q.x n).χ 1 = Product.e ((frequencies Q).x n) := by
    rw [slope_one]
    simp only [frequencies, freq, Product.e, AddCircle.toCircle_apply_mk, div_one, phase]
  exact CorrectedMean.product_from_probe (fun n => (Q.x n).f) (fun n => (Q.x n).g)
    (fun n => (Q.x n).h) (fun n => (Q.x n).χ) (frequencies Q) he
    (fun n => (Q.x n).max) hξ hq ht.X ht.angle (hU.estimates hq) (hi.estimates hq)
    ht.rounded (ht.sumBound hU hi hj hh hq) (ht.stepBound hU hi hj hh hq)
    hU.lift hi.lift (hh.fit hq).1 (hj.fit hq).1 (hU.fit hq).1 (hi.fit hq).1


variable {α : Type}

/-- The unit gate compares its wire to the tested physical unit. The
quantifiers over the auxiliary product reports and tables allow each
product its own witnesses, while the register tables remain shared. -/
def GateTest (ξ : ℝ) (u : α) (P : α → Wire M) : Gate α → Prop
  | .zero i => (𝔼 t, bad (Near (10 * delta) ((P i).W.f t))) ≤ ξ
  | .one i => (𝔼 t, bad (Near (10 * delta) ((P i).W.f t - (P u).W.f t))) ≤ ξ
  | .eq i j => (𝔼 t, bad (Near (10 * delta) ((P i).W.f t - (P j).W.f t))) ≤ ξ
  | .add i j h => (𝔼 t, bad (Near (10 * delta)
      ((P h).W.f t - ((P i).W.f t + (P j).W.f t)))) ≤ ξ
  | .mul i j h => ∃ B Q, ProductTest ξ (P u) (P i) (P j) (P h) B Q

structure Tests (ξ : ℝ) (C : List (Gate α)) (u : α) (P : α → Wire M) : Prop where
  hξ : 0 ≤ ξ
  hsmall : q ξ ≤ 1 / 10^6
  wire : ∀ i, WireTest ξ (P i)
  unit : UnitTest ξ (P u)
  gate : ∀ g ∈ C, GateTest ξ u P g

variable {C : List (Gate α)} {u : α} {P : α → Wire M}

theorem Tests.estimates (h : Tests ξ C u P) (i : α) :
    Carry.Estimates (q ξ) (P i).w (P i).a (P i).s (P i).b :=
  (h.wire i).estimates h.hsmall

theorem Tests.fit (h : Tests ξ C u P) (i : α) :
    ScalarFit ξ (P i).W.f (P i).w :=
  (h.wire i).fit h.hsmall

theorem Tests.bound (h : Tests ξ C u P) (i : α) : |(P i).w| < 1 / 200 :=
  (h.fit i).1

theorem Tests.physical (h : Tests ξ C u P) : (P u).w = 1 / 1024 :=
  (h.wire u).physical h.hsmall h.unit

theorem Tests.inRange (h : Tests ξ C u P) (i j : α)
    (hr : Carry.Rounding B (P i).b (P j).b (P i).a (P j).a) (p : ZMod M × ZMod M) :
    InRange (B.sum p) ∧ InRange (B.step p.1) :=
  (h.wire i).inRange (h.wire j) hr p

theorem Tests.holds (h : Tests ξ C u P) {r : α → ℚ}
    (hr : ∀ i, (r i : ℝ) = 1024 * (P i).w)
    (g : Gate α) (hg : GateTest ξ u P g) : Registers.Holds r g := by
  cases g with
  | zero i =>
    change r i = 0
    apply Rat.cast_injective (α := ℝ)
    rw [hr, zero_gate (h.fit i) h.hsmall hg, mul_zero, Rat.cast_zero]
  | one i =>
    change r i = 1
    apply Rat.cast_injective (α := ℝ)
    rw [hr, equality_gate (h.fit i) (h.fit u) h.hsmall hg, h.physical]
    norm_num
  | eq i j =>
    change r i = r j
    apply Rat.cast_injective (α := ℝ)
    rw [hr, hr, equality_gate (h.fit i) (h.fit j) h.hsmall hg]
  | add i j k =>
    change r i + r j = r k
    apply Rat.cast_injective (α := ℝ)
    rw [Rat.cast_add, hr, hr, hr, addition_gate (h.fit i) (h.fit j) (h.fit k) h.hsmall hg,
      mul_add]
  | mul i j k =>
    obtain ⟨B,Q,ht⟩ := hg
    have he := ht.identity (h.wire u) (h.wire i) (h.wire j) (h.wire k) h.hξ h.hsmall
    rw [h.physical] at he
    change r i * r j = r k
    apply Rat.cast_injective (α := ℝ)
    rw [Rat.cast_mul, hr, hr, hr]
    linarith only [he]

/-- Soundness of the bounded register test on a single common cyclic
period. No restriction is made on the pattern of gates or repetition of
variables. Every occurrence is solved by the same rational assignment. -/
theorem Tests.solves (h : Tests ξ C u P) :
    ∃ r : α → ℚ, Registers.Solves C r ∧ ∀ i, (r i : ℝ) = 1024 * (P i).w := by
  choose r hr using fun i => (P i).rational
  exact ⟨r, fun g hg => h.holds hr g (h.gate g hg), hr⟩

end LinearTest.GateFit

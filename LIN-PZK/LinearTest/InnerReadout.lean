import LinearTest.GateFit
import LinearTest.NestedGate
import LinearTest.ExternalFit

/-!
# From conditional rounded probes to a shared valuation witness (P C.2)

Sharing is imposed on the three circular scalar tables and their scalar bin,
before taking any Fourier coefficients. Auxiliary charts may depend on both
outer coordinates. All inner and outer probes have the same cyclic period.
-/

noncomputable section
namespace LinearTest.InnerReadout
open NestedGate GateFit Finset
open Valuation (Charts Reports)
open scoped Classical

abbrev Port := Registers.Wire Slot N
abbrev Raw (M : ℕ) := Triple M × ℝ
abbrev Inner (M : ℕ) := Pair M → Port → GateFit.Wire M

variable {M : ℕ}

def sample (W : GateFit.Wire M) : Raw M := (W.W, W.a)

structure Sharing (U : Inner M) where
  d : Raw M
  V : Raw M
  X : Charts M (Raw M)
  scale : ∀ p, sample (U p .scale) = d
  v : ∀ p, sample (U p (.old .v)) = V
  x : ∀ p, sample (U p (.old .x)) = X.x p.1
  y : ∀ p, sample (U p (.old .y)) = X.y p.2
  s : ∀ p, sample (U p (.old .s)) = X.s (p.1 + p.2)
  w : ∀ p, sample (U p (.old .w)) = X.x (p.1 + 1)

variable [NeZero M]

def number (a : Raw M) : ℚ :=
  Function.invFun (fun x : ℚ => (x : ℝ)) (1024 * Probe.readout a.1.χ a.2)

def values (U : Inner M) (p : Pair M) : Physical :=
  fun j => number (sample (U p j))

theorem cast_values (U : Inner M) (p : Pair M) (j : Port) :
    (values U p j : ℝ) = 1024 * (U p j).w := by
  obtain ⟨r,hr⟩ := (U p j).rational
  change ((Function.invFun (fun x : ℚ => (x : ℝ)) (1024 * (U p j).w) : ℚ) : ℝ) = _
  exact Function.invFun_eq ⟨r,hr⟩

variable {U : Inner M} {B : Reports M}

def Sharing.decoded (h : Sharing U) : Shared (values U) where
  d := number h.d
  V := number h.V
  X := ⟨number ∘ h.X.x, number ∘ h.X.y, number ∘ h.X.s⟩
  scale p := congrArg number (h.scale p)
  v p := congrArg number (h.v p)
  x p := congrArg number (h.x p)
  y p := congrArg number (h.y p)
  s p := congrArg number (h.s p)
  w p := congrArg number (h.w p)

/-- A common conditional failure bound on the active tests at root p.
The deterministic range conditions may also fail at roots of error one. -/
def LocalChecks (B : Reports M) (U : Inner M) (p : Pair M) (b : ℝ) : Prop :=
  (∀ i, WireTest b (U p i)) ∧ UnitTest b (U p .unit) ∧
  ∀ g ∈ Registers.compile (circuit (B.sum p) (B.step p.1)), GateTest b .unit (U p) g

structure Checks (B : Reports M) (U : Inner M) (err : Pair M → ℝ) : Prop where
  pos : ∀ p, 0 ≤ err p
  total : (∑ p, err p) ≤ (M : ℝ)^2 / 10^22
  localTests : ∀ p, err p < 1 → LocalChecks B U p (err p)

variable {err : Pair M → ℝ}

theorem Checks.few (h : Checks B U err) :
    (failures (fun p => err p ≤ 1 / 10^20) : ℝ) ≤ (M : ℝ)^2 / 100 := by
  have hh : (∑ p, (if ¬err p ≤ 1 / 10^20 then (1 : ℝ) / 10^20 else 0)) ≤ ∑ p, err p := by
    apply sum_le_sum
    intro p _
    split
    · exact (lt_of_not_ge (by assumption)).le
    · exact h.pos p
  rw [← sum_filter, sum_const, nsmul_eq_mul] at hh
  unfold failures
  linarith only [hh,h.total]

theorem Checks.valid (h : Checks B U err) (p : Pair M) (hp : err p ≤ 1 / 10^20)
    (hr : NestedGate.InRange (B.sum p) ∧ NestedGate.InRange (B.step p.1)) :
    Valid B (values U) p := by
  obtain ⟨hw,hu,hg⟩ := h.localTests p (hp.trans_lt (by norm_num))
  have ht : Tests (err p) (Registers.compile (circuit (B.sum p) (B.step p.1))) .unit (U p) :=
    ⟨h.pos p, ExternalFit.q_small (hp.trans (by norm_num)), hw, hu, hg⟩
  exact ⟨hr.1, hr.2, fun g hmem => ht.holds (cast_values U p) g (ht.gate g hmem)⟩

theorem decoded_rows (hs : Sharing U) (h : Checks B U err)
    (hr : ∀ p : Pair M, NestedGate.InRange (B.sum p) ∧ NestedGate.InRange (B.step p.1)) :
    ∃ V : ℚˣ, ∃ X : Charts M ℚˣ,
      (failures (Valuation.DecodedRows B V X) : ℝ) ≤ (M : ℝ)^2 / 100 :=
  rows hs.decoded ((Nat.cast_le.mpr (failures_mono
    (fun p hp => h.valid p hp (hr p)))).trans h.few)

end LinearTest.InnerReadout

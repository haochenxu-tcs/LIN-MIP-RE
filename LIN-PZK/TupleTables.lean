import TupleShared
import LinearTest.ArithmeticSequence
import LinearTest.HonestGateRecovery

/-!
# Simultaneous arithmetic tables for the tuple relation (§3)

The template, including its integers that need nested tests, is fixed before
the number of certificate locations or the common period is chosen. Both
the outer and inner registers are shared as actual rounded probes. The
soundness proof starts from the measured gate and rounding tests.
-/
noncomputable section
namespace PZK.Tuple.Template
open LinearTest
open LinearTest.Registers (compile)
open LinearTest.Arithmetic (NestedChecks ExactInner InnerRates)
open LinearTest.HonestGate (wire GridTests)
open LinearTest.Valuation (Frequency)

variable {n : ℕ} {P : (Fin n → ℕ) → Prop} (A : Template P)
variable {M : ℕ} [NeZero M] {ξ : ℝ}

/-- A single measured tuple, at the level of scalar probes and inner checks. -/
structure Joint (ξ : ℝ) (T : A.Reg → GateFit.Wire M) : Prop where
  gates : GateFit.Tests ξ (compile A.gates) .unit T
  nested : ∀ j, NestedChecks (T (.old j)) (T .scale)

/-- Rigidity of the measured frequencies, including a nonzero common divisor. -/
theorem decode {T : A.Reg → GateFit.Wire M} (h : A.Joint ξ T) :
    (T .scale).w ≠ 0 ∧
      ∃ x, P x ∧ ∀ k, (T (.old (A.input k))).w = (T .scale).w * (x k : ℝ) := by
  obtain ⟨r,hr,hw⟩ := h.gates.solves
  have hd : (T .scale).w ≠ 0 := by
    intro e
    have he : (r .scale : ℝ) = 0 := by rw [hw,e,mul_zero]
    exact (Registers.sound hr).1 (by exact_mod_cast he)
  exact A.recover_frequency r (fun j => (T j).w) hr hw
    (fun j => Arithmetic.ratio h.gates (.old j) .scale hd (h.nested j))

/-- The error budget in the inner circuit is averaged over pairs of roots. -/
structure Measurements (J : ℕ) (ξ : ℝ) (T : A.Reg → GateFit.Wire M) : Prop where
  nonneg : 0 ≤ ξ
  wire : ∀ i, GateFit.WireTest ξ (T i)
  unit : GateFit.UnitTest ξ (T .unit)
  gate : ∀ g ∈ compile A.gates, GateFit.GateTest ξ .unit T g
  inner : ∀ i, InnerRates J ξ (T (.old i)) (T .scale)

theorem of_measurements {T : A.Reg → GateFit.Wire M} {J : ℕ}
    (h : A.Measurements J ξ T) (hξ : ξ ≤ 1 / 10^16) (hj : J * ξ ≤ 1 / 10^22) :
    A.Joint ξ T :=
  ⟨⟨h.nonneg,ExternalFit.q_small hξ,h.wire,h.unit,h.gate⟩,
    fun i => (h.inner i).measured hj⟩

/-- Equality of the scale and input readings across two locations forces
equality of the underlying integers even for unbounded inputs. -/
theorem equal_input {d x y : ℝ} {m n : ℕ}
    (hd : d ≠ 0) (hx : x = d * (m : ℝ)) (hy : y = d * (n : ℝ))
    (he : x = y) : m = n := by
  rw [hx,hy] at he
  exact_mod_cast mul_left_cancel₀ hd he

variable {I : Type}

/-- One grid and one triple of auxiliary tables suffice for all locations,
including an empty index type. Equal entries have identical rounded tables. -/
structure Honest (d : ℝ) (x : I → Fin n → ℕ)
    (T : I → A.Reg → GateFit.Wire M) : Prop where
  period : Frequency M d
  gates : ∀ i, GridTests (compile A.gates) .unit (T i)
  nested : ∃ one root scale, ∀ i j, ExactInner (T i (.old j)) (T i .scale) one root scale
  scale : ∀ i, T i .scale = wire M d
  input : ∀ i k, T i (.old (A.input k)) = wire M (d * (x i k : ℝ))
  scale_read : ∀ i, (T i .scale).w = d
  input_read : ∀ i k, (T i (.old (A.input k))).w = d * (x i k : ℝ)

theorem measured {d : ℝ} {x : I → Fin n → ℕ} {T : I → A.Reg → GateFit.Wire M}
    (h : A.Honest d x T) (i : I) : A.Joint 0 (T i) := by
  obtain ⟨_,_,_,hn⟩ := h.nested
  exact ⟨(h.gates i).tests, fun j => (hn i j).measured⟩

/-- Simultaneous perfect arithmetic tables. A single application of the
common-period lemma covers every old register at every tuple location. -/
theorem construct [Fintype I] (x : I → Fin n → ℕ) (hx : ∀ i, P (x i))
    {ε : ℝ} (hε : 0 < ε) {N : ℕ} (hN : 0 < N) :
    ∃ (M : ℕ) (_ : NeZero M) (d : ℝ) (T : I → A.Reg → GateFit.Wire M),
      1024 ∣ M ∧ N ∣ M ∧ 0 < d ∧ d < ε ∧ A.Honest d x T := by
  classical
  letI : Fintype A.W := A.finite
  obtain ⟨s,r,hs,hsmall,hr⟩ := A.lift_all x hx (lt_min hε zero_lt_one)
  let d := (s : ℝ) / 1024
  let w (i : I) (j : A.Reg) := (r i j : ℝ) / 1024
  have hd : 0 < d := div_pos (by exact_mod_cast hs) (by norm_num)
  have hdε : d < ε := by
    dsimp [d]
    linarith only [hε,(lt_min_iff.mp hsmall).1]
  have hbd : |d| ≤ 1/2 := by
    rw [abs_of_pos hd]
    dsimp [d]
    linarith only [(lt_min_iff.mp hsmall).2]
  have hb (i : I) (j : A.Reg) : |(r i j : ℝ)| ≤ 4 := by
    exact_mod_cast ((hr i).2.2.2.1 j).trans (by norm_num : (2:ℚ) ≤ 4)
  have hbw (i : I) (j : A.Reg) : |w i j| ≤ 4/1024 := HonestGate.small (hb i j)
  have he (i : I) : w i .scale = d := by simp only [w,d,(hr i).2.2.1]
  have hv (i : I) (k : Fin n) : w i (.old (A.input k)) = d * (x i k : ℝ) := by
    dsimp only [w]
    rw [(hr i).2.2.2.2.1,Rat.cast_mul,Rat.cast_natCast]
    dsimp [d]
    ring
  have hi (p : I × A.W) : ∃ k : ℤ, w p.1 (.old p.2) / d = (k : ℝ) := by
    obtain ⟨k,hk⟩ := (hr p.1).2.2.2.2.2 p.2
    refine ⟨k, ?_⟩
    dsimp only [w,d]
    rw [
      div_div_div_cancel_right₀ (by norm_num : (1024 : ℝ) ≠ 0)]
    exact_mod_cast hk
  let raw : Option (I × A.Reg) → ℚ := fun o =>
    (o.elim s (fun p => r p.1 p.2)) / 1024
  obtain ⟨K,hK,hNK,hf⟩ := NestedGate.finite_period hN raw
  letI : NeZero K := ⟨hK.ne'⟩
  have hfd : Frequency K d := by
    simpa only [raw,Option.elim_none,Rat.cast_div,Rat.cast_ofNat] using hf none
  have hfw (i : I) (j : A.Reg) : Frequency K (w i j) := by
    simpa only [raw,Option.elim_some,Rat.cast_div,Rat.cast_ofNat] using hf (some (i,j))
  obtain ⟨M,hM,h0,hKM,a,U,_,_,hU⟩ := NestedGate.honest_grid
    (fun p : I × A.W => hfw p.1 (.old p.2)) hfd hd.ne'
    (fun p => (hbw p.1 (.old p.2)).trans (by norm_num)) hbd hi
  have hf' (i : I) (j : A.Reg) := NestedGate.frequency_multiple hKM (hfw i j)
  let T (i : I) (j : A.Reg) := wire M (w i j)
  have hread (i : I) (j : A.Reg) : (T i j).w = w i j :=
    HonestGate.readout_eq (hf' i j) (hbw i j)
  refine ⟨M,hM,d,T,h0,hNK.trans hKM,hd,hdε,NestedGate.frequency_multiple hKM hfd,
    fun i => HonestGate.gridTests (hr i).1 (hr i).2.1 (hb i) (hf' i),?_,
    fun i => congrArg (wire M) (he i),fun i k => congrArg (wire M) (hv i k),
    fun i => (hread i _).trans (he i),fun i k => (hread i _).trans (hv i k)⟩
  refine ⟨wire M (1/1024),wire M ((a : ℝ)/1024),
    wire M (((2-a*a : ℚ) : ℝ)/1024),fun i j => ?_⟩
  obtain ⟨⟨hrd,hsh,_,haux⟩,ht⟩ := hU (i,j)
  rw [show T i .scale = wire M d from congrArg (wire M) (he i)]
  exact ⟨_,U (i,j),hrd,hsh,fun p => ⟨haux p,ht p⟩⟩

end PZK.Tuple.Template

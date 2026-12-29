import LinearTest.HonestGateWire

/-!
# Rounding bounds and exact reports of honest registers

A nearest-bin error of at most Δ/2 on each signed lift changes any real
carry by at most 3Δ/2. The carry before rounding is integral. The proof
works for any positive period allowing the frequencies.
-/

noncomputable section
namespace LinearTest.HonestGate
open Coefficient (mesh delta probe Near bin_error)
open Valuation
open Finset
open Probe (bad)
open scoped BigOperators Classical

variable {M : ℕ} {w u i : ℝ}

theorem lift_IsLift (M : ℕ) (w : ℝ) : IsLift w (lift (M := M) w) := by
  intro n
  exact ⟨-round ((n.val : ℝ) * w), by rw [lift, Int.cast_neg, sub_eq_add_neg]⟩

theorem lift_abs (w : ℝ) (n : ZMod M) : |lift w n| ≤ 1/2 :=
  abs_sub_round _

theorem honest (M : ℕ) (w : ℝ) : Honest w (charts M w) :=
  ⟨lift_IsLift M w, lift_IsLift M w, lift_IsLift M w⟩

theorem signed_error (x : ℝ) : |signedBin x - x| ≤ delta / 2 := by
  have hp : (0 : ℝ) < mesh := by norm_num [mesh]
  rw [signedBin, div_sub' hp.ne', abs_div, abs_of_pos hp, abs_sub_comm, mul_comm (mesh : ℝ)]
  exact (div_le_div_of_nonneg_right (abs_sub_round _) hp.le).trans_eq (by unfold delta; ring)

theorem lift_frequency (hw : Frequency M w) (n : ZMod M) : Frequency M (lift w n) := by
  obtain ⟨k, hk⟩ := hw
  obtain ⟨l, hl⟩ := lift_IsLift M w n
  refine ⟨n.val * k + M * l, ?_⟩
  push_cast
  rw [hl, ← hk]
  ring

variable [NeZero M]

theorem sum_exact (hw : Frequency M w) (m n : ZMod M) :
    sumCarry (charts M w) m n = (round (sumCarry (charts M w) m n) : ℝ) := by
  obtain ⟨k,hk⟩ := integral_sumCarry hw (honest M w) m n
  rw [hk, round_intCast]

theorem step_exact (hw : Frequency M w) (n : ZMod M) :
    stepCarry (charts M w) w n = (round (stepCarry (charts M w) w n) : ℝ) := by
  obtain ⟨k,hk⟩ := integral_stepCarry hw (honest M w) n
  rw [hk, round_intCast]

theorem rounded {x y z : ℝ} {k : ℤ} (hk : x + y - z = (k : ℝ)) :
    Carry.Rounded (signedBin x + signedBin y - signedBin z) k := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (signed_error x)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (signed_error y)
  obtain ⟨h₅,h₆⟩ := abs_le.mp (signed_error z)
  have hd : delta ≤ 1/100 := by norm_num [delta,mesh]
  apply abs_le.mpr
  constructor <;> linarith

theorem rounding (hu : Frequency M u) (hi : Frequency M i) :
    Carry.Rounding (reports M u i) (bins M u) (bins M i) (signedBin u) (signedBin i) :=
  ⟨fun p => rounded (sum_exact hu p.1 p.2), fun p => rounded (sum_exact hi p.1 p.2),
   fun n => rounded (step_exact hu n), fun n => rounded (step_exact hi n)⟩

theorem bad_zero {P : Prop} (hp : P) : bad P = 0 := by rw [Probe.bad, if_pos hp]

theorem tripleTest {v : ZMod M → ℝ} (hv : ∀ n, Frequency M (v n)) :
    GateFit.TripleTest 0 (fun n => triple M (v n)) := by
  have he (n t r : ZMod M) := bad_zero (Coefficient.triple (hv n) t r)
  simp only [GateFit.TripleTest, Probe.tripleFailure, triple, he, expect_const_zero, le_refl]

theorem derivative (hw : Frequency M w) (t : ZMod M) :
    Near delta (probe w (t+1) - probe w t - w) := by
  have hl : IsLift w (fun n : ZMod M => (n.val : ℝ) * w) :=
    fun _ => ⟨0, by simp⟩
  obtain ⟨m,hm⟩ := hl.atNat hw (t.val + 1)
  rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val, Nat.cast_add, Nat.cast_one] at hm
  have h (n : ZMod M) : Near (delta / 2) (probe w n - (n.val : ℝ) * w) := bin_error _
  obtain ⟨j,hj⟩ := h (t+1)
  obtain ⟨k,hk⟩ := h t
  refine ⟨j-k+m, ?_⟩
  push_cast
  obtain ⟨a,b⟩ := abs_le.mp hj
  obtain ⟨c,d⟩ := abs_le.mp hk
  apply abs_le.mpr
  constructor <;> linarith

end LinearTest.HonestGate

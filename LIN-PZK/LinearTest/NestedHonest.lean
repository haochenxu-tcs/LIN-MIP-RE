import LinearTest.NestedPeriod
import LinearTest.HonestGateLemmas
import LinearTest.InnerReadout

/-!
# Honest outer reports and shared inner tables

A nearest-integer lift is unchanged on passage to any larger multiple
of the period. This ensures that the guards built from the pulled-back
reports agree with those computed on the new period. All shared entries
agree before any Fourier readout, including the scalar bin.
-/

noncomputable section
namespace LinearTest.NestedGate
open Valuation InnerReadout
open HonestGate (charts lift reports wire)

variable {M L : ℕ} {w : ℝ}

theorem frequency_multiple (h : M ∣ L) (hw : Frequency M w) : Frequency L w := by
  obtain ⟨m,rfl⟩ := h
  obtain ⟨k,hk⟩ := hw
  refine ⟨(m : ℤ)*k, ?_⟩
  rw [Nat.cast_mul, mul_comm (M : ℝ), mul_assoc, hk, Int.cast_mul, Int.cast_natCast]

/-- The shift is respected already for the real representatives. -/
theorem lift_project [NeZero L] (h : M ∣ L) (hw : Frequency M w) (n : ZMod L) :
    lift w (project h n) = lift w n := by
  have hp : project h n = (n.val : ZMod M) := by
    rw [← map_natCast (project h) n.val, ZMod.natCast_zmod_val]
  obtain ⟨k,hk⟩ := (HonestGate.honest M w).1.atNat hw n.val
  change lift w (n.val : ZMod M) = _ at hk
  have hz (x : ℝ) : round (x - (round x : ℝ)) = 0 := by
    rw [sub_eq_add_neg, ← Int.cast_neg, round_add_intCast, add_neg_cancel]
  have ho : round (lift w (n.val : ZMod M)) = 0 := hz _
  rw [hk,round_add_intCast] at ho
  rw [hp,hk,show k = -round ((n.val : ℝ) * w) by omega, Int.cast_neg, lift, sub_eq_add_neg]

variable [NeZero M] {u v : ℝ}

/-- At the enlarged period, the computed reports are exactly the
pullbacks of the original reports. -/
theorem reports_project [NeZero L] (h : M ∣ L) (hu : Frequency M u) (hv : Frequency M v) :
    reports L u v = pullReports h (reports M u v) := by
  simp only [reports, pullReports, Function.comp_def, pairMap, sumCarry, stepCarry,
    charts, ← map_add, ← map_one (project h), lift_project h hu, lift_project h hv]

private theorem carry_bound {a b c : ℝ}
    (ha : |a| ≤ 1/2) (hb : |b| ≤ 1/2) (hc : |c| ≤ 1/2) :
    -2 ≤ round (a + b - c) ∧ round (a + b - c) ≤ 2 := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp ha
  obtain ⟨h₃,h₄⟩ := abs_le.mp hb
  obtain ⟨h₅,h₆⟩ := abs_le.mp hc
  obtain ⟨h₇,h₈⟩ := abs_le.mp (abs_sub_round (a+b-c))
  have h : (-2 : ℝ) ≤ (round (a+b-c) : ℝ) ∧ (round (a+b-c) : ℝ) ≤ 2 := by
    constructor <;> linarith
  exact_mod_cast h

theorem report_range (hu : |u| ≤ 1/2) (hv : |v| ≤ 1/2) (p : Pair M) :
    InRange ((reports M u v).sum p) ∧ InRange ((reports M u v).step p.1) := by
  have bound (w : ℝ) (z : ZMod M) : |lift w z| ≤ 1/2 := abs_sub_round _
  have s (w : ℝ) := carry_bound (bound w p.1) (bound w p.2) (bound w (p.1 + p.2))
  have t (w : ℝ) (h : |w| ≤ 1/2) := carry_bound (bound w p.1) h (bound w (p.1 + 1))
  exact ⟨⟨(s u).1,(s u).2,s v⟩,⟨(t u hu).1,(t u hu).2,t v hv⟩⟩

/-- The rounded inner tables are deterministic functions of their
physical scalar values. -/
def rounded (r : Pair M → Physical) : Inner M :=
  fun p i => wire M ((r p i : ℝ) / 1024)

def raw (M : ℕ) (x : ℚ) : Raw M := sample (wire M ((x : ℝ) / 1024))

def sharing_rounded {r : Pair M → Physical} (h : Shared r) : Sharing (rounded r) where
  d := raw M h.d
  V := raw M h.V
  X := ⟨raw M ∘ h.X.x, raw M ∘ h.X.y, raw M ∘ h.X.s⟩
  scale p := congrArg (raw M) (h.scale p)
  v p := congrArg (raw M) (h.v p)
  x p := congrArg (raw M) (h.x p)
  y p := congrArg (raw M) (h.y p)
  s p := congrArg (raw M) (h.s p)
  w p := congrArg (raw M) (h.w p)

/-- The actual guards on the common period and the solved physical
circuits agree, including every translated read. The only arithmetic
input is a finite family of frequencies with integral ratios. -/
theorem physical_tables {I : Type} [Fintype I] {wi : I → ℝ} {wd : ℝ}
    (hwi : ∀ i, Frequency M (wi i)) (hwd : Frequency M wd) (hd : wd ≠ 0)
    (hbi : ∀ i, |wi i| ≤ 1/2) (hbd : |wd| ≤ 1/2)
    (hk : ∀ i, ∃ k : ℤ, wi i / wd = (k : ℝ)) :
    ∃ (L : ℕ) (_ : NeZero L), 1024 ∣ L ∧ M ∣ L ∧
      ∃ (a : ℚ) (r : I → Pair L → Physical), 0 < 2 - a*a ∧ 2 - a*a < 1 ∧
      ∀ i, Nonempty (Shared (r i)) ∧
        (∀ p, Valid (reports L (wi i) wd) (r i) p) ∧
        (∀ p j, |r i p j| ≤ 2) ∧ (∀ p j, Frequency L ((r i p j : ℝ) / 1024)) ∧
        (∀ p, r i p .unit = 1 ∧ r i p .root = a ∧ r i p .scale = 2 - a*a) := by
  let B := fun i => reports M (wi i) wd
  let A := fun i => charts M (wi i)
  let d := charts M wd
  have hs (i : I) (p : Pair M) : SumAccurate (B i) (A i) d p :=
    ⟨HonestGate.sum_exact (hwi i) _ _, HonestGate.sum_exact hwd _ _⟩
  have ht (i : I) (n : ZMod M) : StepAccurate (B i) (A i) d (wi i) wd n :=
    ⟨HonestGate.step_exact (hwi i) n, HonestGate.step_exact hwd n⟩
  obtain ⟨L,hL,hu,h,a,k,X,_,_,hδ,hδ1,_,he⟩ :=
    honest_common_period hwi hwd hd (fun i => HonestGate.honest M (wi i))
      (HonestGate.honest M wd) hk hs ht (fun i => report_range (hbi i) hbd)
      (ε := 1) zero_lt_one
  letI : NeZero L := ⟨hL.ne'⟩
  let r := fun i => encoded (B i) (Valuation.two ^ k i) (X i) a ∘ pairMap h
  refine ⟨L, inferInstance, hu, h, a, r, hδ, hδ1, fun i => ?_⟩
  obtain ⟨_,hs',hv,hb,hf⟩ := he i
  refine ⟨hs',?_,hb,hf,fun _ => ⟨rfl,rfl,rfl⟩⟩
  rw [reports_project h (hwi i) hwd]
  exact hv

end LinearTest.NestedGate

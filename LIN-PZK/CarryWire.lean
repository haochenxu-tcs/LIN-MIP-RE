import CarryThreshold
import LinearTest.GateFit

/-!
# A common rational value for shared probes

A fitted value is unique from its first table alone. In particular the
auxiliary charts, bins, and unrelated gates of two circuits need not
coincide when they refer to the same probe.
-/

noncomputable section
namespace PZK.Carry
open LinearTest LinearTest.Probe Finset
open Coefficient (Near delta)
open scoped Classical BigOperators

variable {M : ℕ} [NeZero M] {ξ : ℝ} {f : ZMod M → ℝ} {x y : ℝ}

/-- The period gives an integral frequency for a fitted scalar. -/
theorem Fit.frequency (h : Fit ξ f x) : Valuation.Frequency M (x / 1024) := by
  obtain ⟨_,_,χ,_,he,_⟩ := h
  have h₀ : phase (M * (x / 1024)) = 1 := by
    rw [phase_nat, ← he, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self,
      zero_mul, AddChar.map_zero_eq_one]
  obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp ((phase_mod_one _).mp h₀)
  rw [zsmul_eq_mul, mul_one] at hk
  exact ⟨k,hk.symm⟩

theorem Fit.rational (h : Fit ξ f x) : ∃ r : ℚ, (r : ℝ) = x := by
  obtain ⟨k,hk⟩ := h.frequency
  have hn : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  refine ⟨1024 * (k : ℚ) / M, ?_⟩
  push_cast
  rw [div_eq_iff hn, ← hk]
  ring

theorem Fit.unique (hx : Fit ξ f x) (hy : Fit ξ f y) (hsmall : q ξ ≤ 1 / 10^6) : x = y := by
  have hδ : Near (10 * delta) 0 := ⟨0, by norm_num [delta, Coefficient.mesh]⟩
  have hq : q (max ξ 0) = q ξ := by
    rcases le_total ξ 0 with h|h
    · simp [q,max_eq_right h,Real.sqrt_eq_zero_of_nonpos h]
    · rw [max_eq_left h]
  have hx' : ScalarFit (max ξ 0) f (x/1024) := by simpa only [ScalarFit,hq] using hx
  have hy' : ScalarFit (max ξ 0) f (y/1024) := by simpa only [ScalarFit,hq] using hy
  have hcheck : (𝔼 t, bad (Near (10 * delta) (f t - f t))) ≤ max ξ 0 := by
    simp [bad,hδ]
  have he := equality_gate hx' hy' (hq.trans_le hsmall) hcheck
  linarith

/-- Set the readout to zero for a table with no fitted value. -/
def read (ξ : ℝ) (f : ZMod M → ℝ) : ℚ :=
  if h : ∃ r : ℚ, Fit ξ f (r : ℝ) then h.choose else 0

theorem Fit.read_eq (h : Fit ξ f x) (hs : q ξ ≤ 1 / 10^6) : (read ξ f : ℝ) = x := by
  obtain ⟨r,hr⟩ := h.rational
  have hr' : ∃ r : ℚ, Fit ξ f (r:ℝ) := ⟨r,by rwa [hr]⟩
  rw [read, dif_pos hr']
  exact Fit.unique hr'.choose_spec h hs

theorem wire_fit {P : GateFit.Wire M} (ht : GateFit.WireTest ξ P)
    (hs : q ξ ≤ 1 / 10^6) : Fit ξ P.W.f (1024 * P.w) := by
  unfold Fit
  rw [mul_div_cancel_left₀ _ (by norm_num : (1024:ℝ) ≠ 0)]
  exact ht.fit hs

theorem wire_read {P : GateFit.Wire M} (ht : GateFit.WireTest ξ P)
    (hs : q ξ ≤ 1 / 10^6) : (read ξ P.W.f : ℝ) = 1024 * P.w :=
  (wire_fit ht hs).read_eq hs

theorem wire_read_fit {P : GateFit.Wire M} (ht : GateFit.WireTest ξ P)
    (hs : q ξ ≤ 1 / 10^6) : Fit ξ P.W.f (read ξ P.W.f : ℝ) := by
  rw [wire_read ht hs]
  exact wire_fit ht hs

/-- Every gate in a successful instance sees precisely the shared rational values. -/
theorem circuit {α : Type} {C : List (Registers.Gate α)} {u : α} {P : α → GateFit.Wire M}
    (h : GateFit.Tests ξ C u P) :
    Registers.Solves C (fun i => read ξ (P i).W.f) ∧
      ∀ i, Fit ξ (P i).W.f (read ξ (P i).W.f : ℝ) :=
  ⟨fun g hg => h.holds (fun i => wire_read (h.wire i) h.hsmall) g (h.gate g hg),
    fun i => wire_read_fit (h.wire i) h.hsmall⟩

/-- A direct check in ℚ of the decoded carry equation for four measured wires. -/
theorem rational_comparison {A B C R : GateFit.Wire M} {k : ℕ}
    (hk : k ≤ 1) (hs : q ξ ≤ 1 / 10^6)
    (ha : GateFit.WireTest ξ A) (hb : GateFit.WireTest ξ B)
    (hc : GateFit.WireTest ξ C) (hr : GateFit.WireTest ξ R)
    (ht : comparison A.W.f B.W.f C.W.f R.W.f k ≤ ξ) :
    read ξ A.W.f + read ξ B.W.f = read ξ C.W.f + k * read ξ R.W.f := by
  apply Rat.cast_injective (α := ℝ)
  push_cast
  exact exact_comparison hk hs (wire_read_fit ha hs) (wire_read_fit hb hs)
    (wire_read_fit hc hs) (wire_read_fit hr hs) ht

end PZK.Carry

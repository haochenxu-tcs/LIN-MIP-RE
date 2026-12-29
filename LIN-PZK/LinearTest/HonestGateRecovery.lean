import LinearTest.HonestGateComplete

/-!
# Exact recovery of an honest rational assignment

Although the Fourier fit uses a choice of maximizer, the real scalar
readout on an honest rounded probe is uniquely determined. We compare
against the unrounded probe at the known exact character. This works
at every eligible period, including a nonminimal one.
-/

noncomputable section
namespace LinearTest.HonestGate
open Coefficient (probe mesh delta Near)
open Finset Probe Valuation
open scoped BigOperators Classical

variable {M : ℕ} [NeZero M] {w : ℝ}

private def unrounded (w : ℝ) (t : ZMod M) : ℝ := (t.val : ℝ) * w

private theorem unrounded_lift (M : ℕ) (w : ℝ) :
    IsLift w (unrounded (M := M) w) := fun _ => ⟨0, by simp [unrounded]⟩

private def exactChar (hw : Frequency M w) : AddChar (ZMod M) ℂ where
  toFun t := phase (unrounded w t)
  map_zero_eq_one' := by simp [unrounded, phase]
  map_add_eq_mul' x y := by
    obtain ⟨k,hk⟩ := (unrounded_lift M w).atNat hw (x.val+y.val)
    rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, Nat.cast_add] at hk
    rw [hk, phase_add, phase_int, mul_one, add_mul, phase_add]
    rfl

private theorem exactChar_one (hw : Frequency M w) : exactChar hw 1 = phase w := by
  obtain ⟨k,hk⟩ := (unrounded_lift M w).atNat hw 1
  change phase (unrounded w (1 : ZMod M)) = phase w
  rw [Nat.cast_one, Nat.cast_one, one_mul] at hk
  rw [hk, phase_add, phase_int, mul_one]

private theorem unrounded_fit (hw : Frequency M w) (hb : |w| ≤ 4/1024) :
    ScalarFit 0 (unrounded (M := M) w) w := by
  refine ⟨hb.trans_lt (by norm_num), 1, exactChar hw, norm_one, exactChar_one hw, ?_⟩
  have hz (t : ZMod M) : phase (unrounded w t) - 1 * exactChar hw t = 0 := by
    rw [one_mul]
    exact sub_self _
  simp only [Fourier.err, Function.comp_apply, hz, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, expect_const_zero]
  exact sq_nonneg _

/-- Recover the exact intended real frequency from its rounded tables. -/
theorem readout_eq (hw : Frequency M w) (hb : |w| ≤ 4/1024) : (wire M w).w = w := by
  have hq : q 0 ≤ 1 / 10^6 := by norm_num [q,delta,mesh]
  apply equality_gate ((wireTest hw hb).fit hq) (unrounded_fit hw hb) hq
  have hz (t : ZMod M) : Near (10*delta) (probe w t - unrounded w t) := by
    obtain ⟨k,hk⟩ := Coefficient.bin_error ((t.val : ℝ) * w)
    exact ⟨k, hk.trans (by norm_num [delta,mesh])⟩
  have he (t : ZMod M) := bad_zero (hz t)
  simp only [wire, triple, he, expect_const_zero, le_refl]

variable {α : Type} {r : α → ℚ} {C : List (Registers.Gate α)} {u : α}

/-- Recover every rational register simultaneously. -/
theorem recover (hb : ∀ i, |(r i : ℝ)| ≤ 4)
    (hf : ∀ i, Frequency M ((r i : ℝ) / 1024))
    {y : α → ℚ} (hy : ∀ i, (y i : ℝ) = 1024 * (wire M ((r i : ℝ)/1024)).w) :
    y = r := by
  funext i
  apply Rat.cast_injective (α := ℝ)
  rw [hy,readout_eq (hf i) (small (hb i))]
  ring

/-- Every original solution has a bounded compilation whose rounded tables
pass the checks and yield that same original solution after decoding. -/
theorem recover_compiled [Fintype α] {x : α → ℚ} (hx : Registers.Solves C x) :
    ∃ k : ℕ, 0 < k ∧ ∀ M : ℕ, ∀ [NeZero M], k ∣ M →
      ∃ P : Registers.Wire α C.length → GateFit.Wire M,
        GridTests (Registers.compile C) .unit P ∧
        ∀ y : Registers.Wire α C.length → ℚ,
          (∀ i, (y i : ℝ) = 1024 * (P i).w) → Registers.decode y = x := by
  classical
  obtain ⟨r,hs,hu,hd,_,ho,_,_,hb⟩ :=
    Registers.bounded_lift hx (by norm_num : (0 : ℝ) < 1)
  have bound (i) : |(r i : ℝ)| ≤ 4 := by
    have h : |(r i : ℝ)| ≤ 2 := by exact_mod_cast hb i
    exact h.trans (by norm_num)
  obtain ⟨k,hk,hf⟩ := period r
  refine ⟨k,hk,?_⟩
  intro N _ hn
  refine ⟨_,gridTests hs hu bound (hf N hn),?_⟩
  intro y hy
  rw [recover bound (hf N hn) hy]
  funext i
  rw [Registers.decode, ho, mul_comm, mul_div_cancel_right₀ _ hd.ne']

end LinearTest.HonestGate

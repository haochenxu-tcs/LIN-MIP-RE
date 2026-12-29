import LinearTest.Scalar
import LinearTest.GateWire

/-!
# From external probes to the real coefficient identity (P, Lemma F.1(ii))

All averages below are uniform. The external offset may determine an arbitrary
integer multiplier of the twist in [-2,2]. In particular the multiplier need
not be a correct carry and need not be independent of the other colors. The
only independence used here is that the multiplier does not depend on t.
-/

noncomputable section
namespace LinearTest.ExternalFit

open Finset Fourier Probe Coefficient
open scoped BigOperators Classical ComplexConjugate

variable {M L E : ℕ} [NeZero M] [NeZero L] {ξ : ℝ}
variable {X Y : Type} [Fintype X] [Fintype Y]

/-- Uniform mean square approximation by affine characters, with a specified
real lift of the character at the generator. -/
def Fit (f : X → ZMod M → ℝ) (w : X → ℝ) (a : ℝ) : Prop :=
  ∃ (γ : X → ℂ) (χ : X → AddChar (ZMod M) ℂ),
    (∀ x, ‖γ x‖ = 1) ∧ (∀ x, χ x 1 = phase (w x)) ∧
    (𝔼 x, err (phase ∘ f x) (γ x) (χ x)) ≤ a

variable {f g : X → ZMod M → ℝ} {w v : X → ℝ} {a b : ℝ}

theorem Fit.mono (h : Fit f w a) (hab : a ≤ b) : Fit f w b := by
  obtain ⟨γ, χ, hγ, hχ, he⟩ := h
  exact ⟨γ, χ, hγ, hχ, he.trans hab⟩

theorem Fit.principal (h : Fit f w a) : Fit f (fun x => Lift.nearest (w x) 0) a := by
  obtain ⟨γ, χ, hγ, hχ, he⟩ := h
  exact ⟨γ, χ, hγ, fun x => by rw [hχ, Lift.phase_nearest], he⟩

theorem Fit.map (h : Fit f w a) (π : Y → X)
    (hp : ∀ d : X → ℝ, (𝔼 y, d (π y)) = 𝔼 x, d x) :
    Fit (fun y => f (π y)) (fun y => w (π y)) a := by
  obtain ⟨γ, χ, hγ, hχ, he⟩ := h
  refine ⟨γ ∘ π, χ ∘ π, fun y => hγ _, fun y => hχ _, ?_⟩
  exact (hp (fun x => err (phase ∘ f x) (γ x) (χ x))).le.trans he

theorem Fit.add (h : Fit f w a) (k : Fit g v b) :
    Fit (fun x t => f x t + g x t) (fun x => w x + v x) (2 * a + 2 * b) := by
  obtain ⟨γ, χ, hγ, hχ, he⟩ := h
  obtain ⟨δ, ψ, hδ, hψ, hd⟩ := k
  refine ⟨fun x => γ x * δ x, fun x => χ x + ψ x,
    fun x => by rw [norm_mul, hγ, hδ, mul_one],
    fun x => by rw [AddChar.add_apply, phase_add, hχ, hψ], ?_⟩
  have hp (x : X) (t : ZMod M) :
      ‖phase (f x t + g x t) - γ x * δ x * (χ x + ψ x) t‖^2 ≤
        2 * ‖phase (f x t) - γ x * χ x t‖^2 + 2 * ‖phase (g x t) - δ x * ψ x t‖^2 := by
    rw [phase_add, AddChar.add_apply, mul_mul_mul_comm (γ x)]
    have ht := norm_sub_le_norm_sub_add_norm_sub (phase (f x t) * phase (g x t))
      (γ x * χ x t * phase (g x t)) (γ x * χ x t * (δ x * ψ x t))
    rw [← sub_mul, ← mul_sub, norm_mul, norm_mul, norm_mul, hγ,
      AddChar.norm_apply, phase_norm, mul_one, mul_one, one_mul] at ht
    linarith only [pow_le_pow_left₀ (norm_nonneg _) ht 2,
      sq_nonneg (‖phase (f x t) - γ x * χ x t‖ - ‖phase (g x t) - δ x * ψ x t‖)]
  have hu := expect_le_expect (s := univ) fun x _ =>
    expect_le_expect (s := univ) fun t _ => hp x t
  simp only [expect_add_distrib, ← mul_expect] at hu
  exact hu.trans (add_le_add (mul_le_mul_of_nonneg_left he (by norm_num))
    (mul_le_mul_of_nonneg_left hd (by norm_num)))

private theorem signed_slice (f : ZMod M → ℝ) (w : ℝ) (γ : ℂ) (χ : AddChar (ZMod M) ℂ)
    (hγ : ‖γ‖ = 1) (hχ : χ 1 = phase w) (k : ℤ) (hk : |k| ≤ 1) :
    ∃ (δ : ℂ) (ψ : AddChar (ZMod M) ℂ), ‖δ‖ = 1 ∧ ψ 1 = phase (k * w) ∧
      err (phase ∘ (fun t => (k : ℝ) * f t)) δ ψ ≤ err (phase ∘ f) γ χ := by
  have hcases : k = 0 ∨ k = 1 ∨ k = -1 := by
    have := abs_le.mp hk
    omega
  rcases hcases with rfl | rfl | rfl
  · refine ⟨1, 0, norm_one, by simp [phase], ?_⟩
    have h0 : 0 ≤ err (phase ∘ f) γ χ := expect_nonneg fun _ _ => sq_nonneg _
    simpa [err, phase] using h0
  · exact ⟨γ, χ, hγ, by simpa using hχ, by simp⟩
  · refine ⟨conj γ, -χ, by rwa [Complex.norm_conj], ?_, ?_⟩
    · simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, AddChar.neg_apply,
        AddChar.map_neg_eq_conj, phase_neg, hχ]
    · apply expect_le_expect
      intro t _
      simp only [Function.comp_apply, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
        phase_neg, AddChar.neg_apply, AddChar.map_neg_eq_conj, ← map_mul,
        ← map_sub, Complex.norm_conj, le_refl]

theorem Fit.signed (h : Fit f w a) (k : X → ℤ) (hk : ∀ x, |k x| ≤ 1) :
    Fit (fun x t => (k x : ℝ) * f x t) (fun x => (k x : ℝ) * w x) a := by
  obtain ⟨γ, χ, hγ, hχ, he⟩ := h
  choose δ ψ hδ hψ hg using fun x =>
    signed_slice (f x) (w x) (γ x) (χ x) (hγ x) (hχ x) (k x) (hk x)
  exact ⟨δ, ψ, hδ, hψ, (expect_le_expect fun x _ => hg x).trans he⟩

theorem Fit.sub (h : Fit f w a) (k : Fit g v b) :
    Fit (fun x t => f x t - g x t) (fun x => w x - v x) (2 * a + 2 * b) := by
  simpa only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, sub_eq_add_neg] using
    h.add (k.signed (fun _ => -1) (by simp))

theorem Fit.scale (h : Fit f w a) (k : X → ℤ) (hk : ∀ x, |k x| ≤ 2) :
    Fit (fun x t => (k x : ℝ) * f x t) (fun x => (k x : ℝ) * w x) (4 * a) := by
  let r x := max (-1) (min 1 (k x))
  have hr (x : X) : |r x| ≤ 1 := by unfold r; rw [abs_le]; omega
  have hs (x : X) : |k x - r x| ≤ 1 := by
    have := abs_le.mp (hk x)
    unfold r
    rw [abs_le]
    omega
  have hp := (h.signed r hr).add (h.signed (fun x => k x - r x) hs)
  simpa only [← add_mul, ← Int.cast_add, add_sub_cancel, show (2 : ℝ) + 2 = 4 by norm_num] using hp

/-- Fourier fit with the principal representative. The choice of maximizing
character on any slice does not affect the bound. -/
theorem from_triple [Nonempty X] (f g j : X → ZMod M → ℝ)
    (h : tripleFailure f g j ≤ ξ) :
    ∃ w, (∀ x, |w x| ≤ 1/2) ∧ Fit f w ((2 * q ξ)^2) := by
  have hmax (x : X) : ∃ χ : AddChar (ZMod M) ℂ,
      ∀ ψ, ‖coeff (phase ∘ j x) ψ‖ ≤ ‖coeff (phase ∘ j x) χ‖ := by
    obtain ⟨χ, _, hχ⟩ := exists_max_image univ
      (fun ψ => ‖coeff (phase ∘ j x) ψ‖) univ_nonempty
    exact ⟨χ, fun ψ => hχ ψ (mem_univ _)⟩
  choose χ hχ using hmax
  obtain ⟨γ, hγ, he⟩ := fit_rounded f g j h χ hχ
  refine ⟨fun x => Lift.nearest (slope (χ x)) 0,
    fun x => by simpa using Lift.nearest_close (slope (χ x)) 0, ?_⟩
  exact Fit.principal (w := fun x => slope (χ x))
    ⟨γ, χ, hγ, fun x => slope_one _, he⟩

/-- A failed frequency congruence costs precisely two in mean square for
the fitted character. The measured row may have arbitrary phase offsets. -/
theorem Fit.congruence [Nonempty X] (h : Fit f w a)
    (hcheck : (𝔼 x, 𝔼 t, bad (Near (50 * delta) (f x t))) ≤ ξ) :
    (𝔼 x, bad (Integral (w x))) ≤ a + (500 * delta)^2 + 4 * ξ := by
  obtain ⟨γ, χ, hγ, hχ, he⟩ := h
  have hδ : 50 * delta ≤ 1 / 32 := by norm_num [delta, mesh]
  have hp (x : X) (t : ZMod M) :
      ‖γ x * χ x t - 1‖^2 ≤
        2 * ‖phase (f x t) - γ x * χ x t‖^2 + 2 * ((500 * delta)^2 +
          4 * bad (Near (50 * delta) (f x t))) := by
    have hc := comparison hδ (f x t) 0
    rw [sub_zero, show phase 0 = 1 by simp [phase]] at hc
    have ht := norm_sub_le_norm_sub_add_norm_sub (γ x * χ x t) (phase (f x t)) 1
    rw [norm_sub_rev (γ x * χ x t) (phase (f x t))] at ht
    linarith only [hc, pow_le_pow_left₀ (norm_nonneg _) ht 2,
      sq_nonneg (‖phase (f x t) - γ x * χ x t‖ - ‖phase (f x t) - 1‖)]
  have hx (x : X) : 2 * bad (Integral (w x)) ≤ (𝔼 t, ‖γ x * χ x t - 1‖^2) := by
    by_cases hw : Integral (w x)
    · rw [bad, if_pos hw, mul_zero]
      exact expect_nonneg fun _ _ => sq_nonneg _
    · have hn : χ x ≠ 0 := by
        intro h0
        have hw' : phase (w x) = 1 := by rw [← hχ, h0, AddChar.zero_apply]
        obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp ((phase_mod_one _).mp hw')
        rw [zsmul_eq_mul, mul_one] at hn
        exact hw ⟨n, hn.symm⟩
      rw [bad, if_neg hw, mul_one, wrong_character _ hn _ (hγ x)]
  have hsum := expect_le_expect (s := univ) fun x _ =>
    (hx x).trans (expect_le_expect fun t _ => hp x t)
  simp only [expect_add_distrib, ← mul_expect, Fintype.expect_const] at hsum
  simp only [err, Function.comp_apply] at he
  linarith only [hsum, he, hcheck]

/-- The exact 1/15 separation in F.4, allowing the measured derivative to
be close to an arbitrary integer, including across the wrap. -/
theorem derivative_separation {p w : ℝ} (hw : |w| ≤ 1/2) (hbig : 1/20 < |w|)
    (hp : Near (1/30) p) : 1/15 ≤ ‖phase p - phase w‖ := by
  obtain ⟨k, hk⟩ := hp
  let b : ℝ := p - k
  have hb : |b| ≤ 1/30 := hk
  have he : phase b = phase p := by rw [show b = p - k by rfl, phase_sub, phase_int, div_one]
  have hd := Lift.distance w b
  rw [he, norm_sub_rev] at hd
  by_contra! h
  have hne : |Lift.nearest w b| < 1/20 := by
    have ht := abs_add_le (Lift.nearest w b - b) b
    rw [sub_add_cancel] at ht
    linarith only [ht, hd, hb, h]
  have hu := abs_sub (w : ℝ) (Lift.nearest w b)
  have hr : |(round (w - b) : ℝ)| < 1 := by
    rw [Lift.nearest, sub_sub_cancel] at hu
    rw [Lift.nearest] at hne
    linarith only [hw, hne, hu]
  have hr' : |round (w - b)| < (1 : ℤ) := by exact_mod_cast hr
  have hz : round (w - b) = 0 := by have := abs_lt.mp hr'; omega
  rw [Lift.nearest, hz, Int.cast_zero, sub_zero] at hne
  exact (lt_asymm hbig hne)

/-- F.4 converts the squared 8q fit for T into the range estimate
ξ + 225 (16q)^2 used in the manuscript. -/
theorem Fit.range_bound [Nonempty X] (h : Fit f w a)
    (hw : ∀ x, |w x| ≤ 1/2)
    (hcheck : (𝔼 x, 𝔼 t, bad (Near (1/30) (f x (t + 1) - f x t))) ≤ ξ) :
    (𝔼 x, bad (|w x| ≤ 1/20)) ≤ ξ + 225 * (4 * a) := by
  obtain ⟨γ, χ, hγ, hχ, he⟩ := h
  have hh (x : X) (t : ZMod M) :
      bad (|w x| ≤ 1/20) ≤ bad (Near (1/30) (f x (t + 1) - f x t)) +
        225 * ‖phase (f x (t + 1)) / phase (f x t) - χ x 1‖^2 := by
    rw [← phase_sub, hχ]
    by_cases hx : |w x| ≤ 1/20
    · rw [bad, if_pos hx]
      unfold bad
      split <;> positivity
    rw [bad, if_neg hx]
    by_cases ht : Near (1/30) (f x (t + 1) - f x t)
    · rw [bad, if_pos ht]
      have hs := derivative_separation (hw x) (lt_of_not_ge hx) ht
      linarith only [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/15) hs 2]
    · rw [bad, if_neg ht]
      exact le_add_of_nonneg_right (by positivity)
  have hd := expect_le_expect (s := univ) fun x _ =>
    derivative_bound (phase ∘ f x) (γ x) (χ x) 1 (fun _ => phase_norm _)
  have hs := expect_le_expect (s := univ) fun x _ =>
    expect_le_expect (s := univ) fun t _ => hh x t
  simp only [Fintype.expect_const, expect_add_distrib, ← mul_expect, Function.comp_apply] at hd hs
  linarith only [hd, hs, he, hcheck]

theorem from_single (f g j : ZMod M → ℝ)
    (h : (𝔼 t, 𝔼 u, bad (Near (10 * delta) (j (t + u) - f t - g u))) ≤ ξ) :
    ∃ w, |w| ≤ 1/2 ∧ ∀ (X : Type) [Fintype X] [Nonempty X],
      Fit (fun _ : X => f) (fun _ => w) ((2 * q ξ)^2) := by
  obtain ⟨w, hw, hf⟩ := from_triple (fun _ : Unit => f) (fun _ => g) (fun _ => j)
    (ξ := ξ) (by rwa [tripleFailure, Fintype.expect_const])
  refine ⟨w (), hw (), fun X _ _ => hf.map (fun _ : X => ()) ?_⟩
  intro d
  rw [Fintype.expect_const]
  simp

theorem from_scalar [Nonempty X] {f : ZMod M → ℝ} {u : ℝ} (h : ScalarFit ξ f u) :
    Fit (fun _ : X => f) (fun _ => u) ((2 * q ξ)^2) := by
  obtain ⟨_, γ, χ, hγ, hχ, he⟩ := h
  exact ⟨fun _ => γ, fun _ => χ, fun _ => hγ, fun _ => hχ, by rwa [Fintype.expect_const]⟩

theorem expect_pair (d : X × Y → ℝ) :
    (𝔼 p, d p) = 𝔼 x, 𝔼 y, d (x, y) := by
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_prod, Fintype.sum_prod_type,
    Nat.cast_mul, ← sum_div, div_div_eq_mul_div, div_mul_eq_div_div_swap]

theorem translated (s : ZMod L) (d : ZMod L → ℝ) :
    (𝔼 x, d (x + s)) = 𝔼 x, d x :=
  Fintype.expect_equiv (Equiv.addRight s) _ d (fun _ => rfl)

theorem paired (d : ZMod L → ℝ) :
    (𝔼 p : ZMod L × ZMod L, d (p.1 + p.2)) = 𝔼 x, d x := by
  have hh (x : ZMod L) : (𝔼 y, d (x + y)) = 𝔼 y, d y :=
    Fintype.expect_equiv (Equiv.addLeft x) _ d (fun _ => rfl)
  simp only [expect_pair, hh, Fintype.expect_const]

/-- The range of B alone gives the requisite integer bound. In particular
no correctness of the coarse position labels is needed on the soundness side. -/
theorem offset_bound (B : ZMod L → ℝ) (hB : ∀ x, B x ∈ Set.Icc (0 : ℝ) 1) (x : ZMod L) :
    |round (B 0 + (x.val : ℝ) / L - B x)| ≤ (2 : ℤ) := by
  have hL : 0 < (L : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hx : (x.val : ℝ) / L < 1 := (div_lt_one hL).mpr (by exact_mod_cast x.val_lt)
  have hx' : 0 ≤ (x.val : ℝ) / L := by positivity
  obtain ⟨h0, h1⟩ := hB 0
  obtain ⟨h2, h3⟩ := hB x
  obtain ⟨hl, hu⟩ := abs_le.mp (abs_sub_round (B 0 + (x.val : ℝ) / L - B x))
  have hp : |(round (B 0 + (x.val : ℝ) / L - B x) : ℝ)| < 3 := by
    rw [abs_lt]
    constructor <;> linarith only [hx, hx', h0, h1, h2, h3, hl, hu]
  have hp' : |round (B 0 + (x.val : ℝ) / L - B x)| < (3 : ℤ) := by exact_mod_cast hp
  omega

/-- Measured T with the t-independent integer computed from the external labels. -/
def T (F : ZMod L → ZMod M → ℝ) (Z : ZMod M → ℝ) (c : ZMod L → ℤ)
    (x : ZMod L) (t : ZMod M) : ℝ := F x t - F 0 t + c x * Z t

def SumCheck (T : ZMod L → ZMod M → ℝ) (Z : ZMod M → ℝ) : ℝ :=
  𝔼 p : ZMod L × ZMod L, 𝔼 t, bad (Near (50 * delta)
    (T (p.1 + p.2) t - T p.1 t - T p.2 t + carry p.1 p.2 * Z t))

def ShiftCheck (T : ZMod L → ZMod M → ℝ) (Z : ZMod M → ℝ) (s : ZMod L)
    (W : ZMod M → ℝ) : ℝ :=
  𝔼 x, 𝔼 t, bad (Near (50 * delta) (T (x + s) t - T x t + carry x s * Z t - W t))

def RangeCheck (T : ZMod L → ZMod M → ℝ) : ℝ :=
  𝔼 x, 𝔼 t, bad (Near (1/30) (T x (t + 1) - T x t))

/-- Exactly the external probe and comparison error budgets used in the proof,
allowing arbitrary real phase colors and any bounded independent-of-t c. -/
structure Tests (L E : ℕ) [NeZero L] (ξ : ℝ) (Wd Wy : ZMod M → ℝ) where
  F : ZMod L → ZMod M → ℝ
  Fu : ZMod L → ZMod M → ℝ
  Ftu : ZMod L → ZMod M → ℝ
  Z : ZMod M → ℝ
  Zu : ZMod M → ℝ
  Ztu : ZMod M → ℝ
  c : ZMod L → ℤ
  hc : ∀ x, |c x| ≤ 2
  hF : tripleFailure F Fu Ftu ≤ ξ
  h0 : (𝔼 t, 𝔼 u, bad (Near (10 * delta) (Ftu 0 (t + u) - F 0 t - Fu 0 u))) ≤ ξ
  hZ : (𝔼 t, 𝔼 u, bad (Near (10 * delta) (Ztu (t + u) - Z t - Zu u))) ≤ ξ
  hsum : SumCheck (T F Z c) Z ≤ ξ
  hd : ShiftCheck (T F Z c) Z 1 Wd ≤ ξ
  hy : ShiftCheck (T F Z c) Z E Wy ≤ ξ
  hrange : RangeCheck (T F Z c) ≤ ξ

variable {Wd Wy Z W : ZMod M → ℝ} {U : ZMod L → ZMod M → ℝ}
variable {u : ZMod L → ℝ} {z wd wy d : ℝ}

def Universal (ξ : ℝ) (Z : ZMod M → ℝ) (z : ℝ) : Prop :=
  ∀ (X : Type) [Fintype X] [Nonempty X],
    Fit (fun _ : X => Z) (fun _ => z) ((2 * q ξ)^2)

omit [NeZero L] in
theorem Universal.carry_fit [Nonempty X] (h : Universal ξ Z z) (r s : X → ZMod L) :
    Fit (fun x t => carry (r x) (s x) * Z t)
      (fun x => carry (r x) (s x) * z) ((2 * q ξ)^2) := by
  let k (x : X) : ℤ := if L ≤ (r x).val + (s x).val then 1 else 0
  have hk (x : X) : |k x| ≤ 1 := by unfold k; split <;> norm_num
  have he (x : X) : (k x : ℝ) = carry (r x) (s x) := by
    unfold k carry
    split <;> norm_num
  simpa only [he] using (h X).signed k hk

/-- The probe fits give an 8q fit for the offset combination. The test at
zero is used here even when zero has tiny mass among all offsets. -/
theorem Tests.fit (H : Tests L E ξ Wd Wy) :
    ∃ z u, |z| ≤ 1/2 ∧ (∀ x, |u x| ≤ 1/2) ∧ Universal ξ H.Z z ∧
      Fit (T H.F H.Z H.c) u ((8 * q ξ)^2) := by
  obtain ⟨f, _, hf⟩ := from_triple H.F H.Fu H.Ftu H.hF
  obtain ⟨f0, _, hf0⟩ := from_single (H.F 0) (H.Fu 0) (H.Ftu 0) H.h0
  obtain ⟨z, hz, hZ⟩ := from_single H.Z H.Zu H.Ztu H.hZ
  have ht := ((hf.sub (hf0 (ZMod L))).add ((hZ (ZMod L)).scale H.c H.hc)).principal
  refine ⟨z, fun x => Lift.nearest (f x - f0 + H.c x * z) 0, hz,
    fun x => by simpa using Lift.nearest_close (f x - f0 + H.c x * z) 0, hZ, ?_⟩
  exact ht.mono (by linarith)

/-- External pairs use both projections and the sum map. Every occurrence of
the twist uses the same fitted frequency z. -/
theorem sum_congruence (hu : Fit U u ((8 * q ξ)^2)) (hz : Universal ξ Z z)
    (hcheck : SumCheck U Z ≤ ξ) :
    (𝔼 p, bad (SumRow u z p)) ≤ 1288 * (q ξ)^2 + (500 * delta)^2 + 4 * ξ := by
  have h1 := hu.map (fun p : ZMod L × ZMod L => p.1)
    (fun d => by simp only [expect_pair, Fintype.expect_const])
  have h2 := hu.map (fun p : ZMod L × ZMod L => p.2)
    (fun d => by simp only [expect_pair, Fintype.expect_const])
  have h3 := hu.map (fun p : ZMod L × ZMod L => p.1 + p.2) paired
  have h4 := hz.carry_fit (X := ZMod L × ZMod L) Prod.fst Prod.snd
  have hp := (((h3.sub h1).sub h2).add h4).mono (b := 1288 * (q ξ)^2) (by linarith)
  exact hp.congruence hcheck

/-- Shifting by any s preserves the external law, so the comparison has
the same cost for s=1 and s=E, independently of E. -/
theorem shift_congruence (s : ZMod L) (hu : Fit U u ((8 * q ξ)^2)) (hz : Universal ξ Z z)
    (hw : ScalarFit ξ W d) (hcheck : ShiftCheck U Z s W ≤ ξ) :
    (𝔼 x, bad (ShiftRow u z s d x)) ≤ 1048 * (q ξ)^2 + (500 * delta)^2 + 4 * ξ := by
  have h1 := hu.map (fun x => x + s) (translated s)
  have h2 := hz.carry_fit (fun x : ZMod L => x) (fun _ => s)
  have hp := (((h1.sub hu).add h2).sub (from_scalar hw)).mono
    (b := 1048 * (q ξ)^2) (by linarith)
  exact hp.congruence hcheck

/-- Conversion to the strict counting hypothesis of the robust sum lemma. -/
theorem counting [Nonempty X] (P : X → Prop) (h : (𝔼 x, bad (P x)) < 1/24) :
    24 * failures P < Fintype.card X := by
  have hcard : 0 < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
  have he : ∑ x, bad (P x) = (failures P : ℝ) := by
    have hp (x : X) : bad (P x) = if ¬ P x then 1 else 0 := by
      by_cases h : P x <;> simp [bad, h]
    simp only [hp, sum_boole, failures]
  rw [Fintype.expect_eq_sum_div_card, he, div_lt_iff₀ hcard] at h
  have ht : 24 * (failures P : ℝ) < Fintype.card X := by linarith
  exact_mod_cast ht

theorem Tests.nonneg (H : Tests L E ξ Wd Wy) : 0 ≤ ξ := by
  refine le_trans ?_ H.hrange
  exact expect_nonneg fun _ _ => expect_nonneg fun _ _ => by unfold bad; split <;> norm_num

private theorem budget (hξ : 0 ≤ ξ) (hs : q ξ ≤ 1 / 10^6) :
    1288 * (q ξ)^2 + (500 * delta)^2 + 4 * ξ < 1 / 10^5 ∧
    1048 * (q ξ)^2 + (500 * delta)^2 + 4 * ξ < 1 / 10^5 ∧
    ξ + 225 * (4 * (8 * q ξ)^2) < 1 / 10^5 := by
  have hd : 0 < delta := by norm_num [delta, mesh]
  have ht : 100 * delta ≤ q ξ := le_add_of_nonneg_right (by positivity)
  have hu : 10 * Real.sqrt ξ ≤ q ξ := le_add_of_nonneg_left (by positivity)
  have hv := pow_le_pow_left₀ (by positivity) ht 2
  have hw := pow_le_pow_left₀ (by positivity) hu 2
  have hh := pow_le_pow_left₀ (le_trans (by positivity) ht) hs 2
  refine ⟨?_, ?_, ?_⟩ <;> linarith only [hv, hw, hh, Real.sq_sqrt hξ, sq_nonneg (q ξ)]

/-- All four frequency error fractions are below 10⁻⁵ before robust decoding. -/
theorem Tests.estimates (H : Tests L E ξ Wd Wy) (hs : q ξ ≤ 1 / 10^6)
    (hd : ScalarFit ξ Wd wd) (hy : ScalarFit ξ Wy wy) :
    ∃ z u, |z| ≤ 1/2 ∧
      (𝔼 p, bad (SumRow u z p)) < 1 / 10^5 ∧
      (𝔼 x, bad (ShiftRow u z 1 wd x)) < 1 / 10^5 ∧
      (𝔼 x, bad (ShiftRow u z (E : ZMod L) wy x)) < 1 / 10^5 ∧
      (𝔼 x, bad (Small u x)) < 1 / 10^5 := by
  obtain ⟨z, u, hz, hu, hZ, hU⟩ := H.fit
  obtain ⟨h1, h2, h3⟩ := budget H.nonneg hs
  exact ⟨z, u, hz, (sum_congruence hU hZ H.hsum).trans_lt h1,
    (shift_congruence _ hU hZ hd H.hd).trans_lt h2,
    (shift_congruence _ hU hZ hy H.hy).trans_lt h2,
    (hU.range_bound hu H.hrange).trans_lt h3⟩

/-- P F.1(ii), starting at the measured external tests and the decoded scalar
fits of H.2(i). Choosing the principal lift of z suffices for the real
unwrap, since 3/20 + 1/2 < 1. No wrapped-pair existence claim is needed. -/
theorem soundness (hL : 1 < L) (hE : E < L) (hs : q ξ ≤ 1 / 10^6)
    (hd : ScalarFit ξ Wd wd) (hy : ScalarFit ξ Wy wy)
    (H : Tests L E ξ Wd Wy) : wy = (E : ℝ) * wd := by
  obtain ⟨z, u, hz, h1, h2, h3, h4⟩ := H.estimates hs hd hy
  have ht : (1 : ℝ) / 10^5 < 1 / 24 := by norm_num
  apply decoded_coefficient (v := u) hL hE hz hd.1 hy.1
  · simpa only [Fintype.card_prod, ZMod.card] using counting _ (h1.trans ht)
  · simpa only [ZMod.card] using counting _ (h2.trans ht)
  · simpa only [ZMod.card] using counting _ (h3.trans ht)
  · simpa only [ZMod.card] using counting _ (h4.trans ht)

/-- One absolute choice of failure budget, independent of E, L and M. -/
theorem q_small (hξ : ξ ≤ 1 / 10^16) : q ξ ≤ 1 / 10^6 := by
  have h : Real.sqrt ξ ≤ 1 / 10^8 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by norm_num, hξ.trans (by norm_num)⟩
  unfold q delta mesh
  norm_num
  linarith only [h]

/-- The literal coefficient computed by rounding the reported positions. -/
def labelOffset (B : ZMod L → ℝ) (x : ZMod L) : ℤ :=
  round (B 0 + (x.val : ℝ) / L - B x)

/-- Inputs to the three-probe and derivative comparisons for one scalar. -/
structure ScalarTests (ξ : ℝ) (D : GateFit.Triple M) (u : ℝ) : Prop where
  triple : (𝔼 t, 𝔼 v, bad (Near (10 * delta) (D.h (t + v) - D.f t - D.g v))) ≤ ξ
  derivative : (𝔼 t, bad (Near (10 * delta) (D.f (t + 1) - D.f t - u))) ≤ ξ
  range : |u| ≤ 1 / 220

theorem ScalarTests.fit {D : GateFit.Triple M} {u : ℝ}
    (h : ScalarTests ξ D u) (hs : q ξ ≤ 1 / 10^6) :
    ScalarFit ξ D.f (readout D.χ u) :=
  scalar_fit_of_tests _ _ _ _ _ D.max h.triple h.derivative h.range hs

/-- The measured form of F.1(ii). Both scalar characters are computed by
the same Fourier maximization as in the arithmetic gates. B can be any
reported positions in [0,1], hence in particular the prescribed eighths. -/
theorem soundness_of_tests (hL : 1 < L) (hE : E < L) (hξ : ξ ≤ 1 / 10^16)
    {D Y : GateFit.Triple M} {ud uy : ℝ}
    (hd : ScalarTests ξ D ud) (hy : ScalarTests ξ Y uy)
    (F : ZMod L → GateFit.Triple M) (Z : GateFit.Triple M)
    (B : ZMod L → ℝ) (hB : ∀ x, B x ∈ Set.Icc (0 : ℝ) 1)
    (hF : tripleFailure (fun x => (F x).f) (fun x => (F x).g) (fun x => (F x).h) ≤ ξ)
    (h0 : (𝔼 t, 𝔼 u, bad (Near (10 * delta) ((F 0).h (t + u) - (F 0).f t - (F 0).g u))) ≤ ξ)
    (hZ : (𝔼 t, 𝔼 u, bad (Near (10 * delta) (Z.h (t + u) - Z.f t - Z.g u))) ≤ ξ)
    (hsum : SumCheck (T (fun x => (F x).f) Z.f (labelOffset B)) Z.f ≤ ξ)
    (hd' : ShiftCheck (T (fun x => (F x).f) Z.f (labelOffset B)) Z.f 1 D.f ≤ ξ)
    (hy' : ShiftCheck (T (fun x => (F x).f) Z.f (labelOffset B)) Z.f E Y.f ≤ ξ)
    (hrange : RangeCheck (T (fun x => (F x).f) Z.f (labelOffset B)) ≤ ξ) :
    readout Y.χ uy = (E : ℝ) * readout D.χ ud := by
  have hs := q_small hξ
  exact soundness hL hE hs (hd.fit hs) (hy.fit hs)
    ⟨fun x => (F x).f, fun x => (F x).g, fun x => (F x).h, Z.f, Z.g, Z.h,
     labelOffset B, offset_bound B hB, hF, h0, hZ, hsum, hd', hy', hrange⟩

/-- Decode the machine register at the common scale w₀. -/
theorem decode_scaled (hL : 1 < L) (hE : E < L) (hs : q ξ ≤ 1 / 10^6)
    {w₀ d y : ℝ} (h₀ : w₀ ≠ 0)
    (hd : ScalarFit ξ Wd (w₀ * d)) (hy : ScalarFit ξ Wy (w₀ * y))
    (H : Tests L E ξ Wd Wy) : y = (E : ℝ) * d := by
  apply mul_left_cancel₀ h₀
  rw [soundness hL hE hs hd hy H]
  ring

end LinearTest.ExternalFit

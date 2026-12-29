import LinearTest.Scalar
import LinearTest.CorrectedMean

/-!
# The frequency equations of §B from the circular comparisons

A family is fitted in mean on a base X. We pull fits along the three
uniform chart maps and the unit translation. This keeps the same fitted
frequency at all uses of a probe, including repeated uses on one slice.
-/

noncomputable section
namespace LinearTest.GateFit

open Finset Fourier Probe
open Product (Phase)
open Coefficient (Near delta)
open scoped BigOperators ComplexConjugate Classical

variable {M : ℕ} [NeZero M] {X : Type} [Fintype X] [Nonempty X] {ξ : ℝ}

def Fit (ξ : ℝ) (f : X → ZMod M → ℝ) (v : X → ℝ) : Prop :=
  ∃ (γ : X → ℂ) (χ : X → AddChar (ZMod M) ℂ),
    (∀ x, ‖γ x‖ = 1) ∧ (∀ x, χ x 1 = phase (v x)) ∧
    (𝔼 x, err (phase ∘ f x) (γ x) (χ x)) ≤ (2 * q ξ)^2

variable {f g l : X → ZMod M → ℝ} {a b c : X → ℝ}

omit [Nonempty X] in
theorem Fit.neg (h : Fit ξ f a) : Fit ξ (fun x t => -f x t) (fun x => -a x) := by
  obtain ⟨γ, χ, hγ, hχ, he⟩ := h
  refine ⟨fun x => conj (γ x), fun x => -χ x, fun x => by rw [Complex.norm_conj, hγ], ?_, ?_⟩
  · intro x
    rw [AddChar.neg_apply, AddChar.map_neg_eq_conj, hχ, phase_neg]
  · refine le_trans (le_of_eq ?_) he
    apply expect_congr rfl
    intro x _
    apply expect_congr rfl
    intro t _
    simp only [Function.comp_apply, phase_neg, AddChar.neg_apply, AddChar.map_neg_eq_conj,
      ← map_mul, ← map_sub, Complex.norm_conj]

theorem scalar_const {F : ZMod M → ℝ} {w : ℝ} (h : ScalarFit ξ F w) :
    Fit ξ (fun _ : X => F) (fun _ => w) := by
  obtain ⟨γ, χ, hγ, hχ, he⟩ := h.2
  exact ⟨fun _ => γ, fun _ => χ, fun _ => hγ, fun _ => hχ, by rwa [Fintype.expect_const]⟩

omit [Nonempty X] in
theorem Fit.pull {Y : Type} [Fintype Y] (h : Fit ξ f a) (p : Y → X)
    (hp : ∀ d : X → ℝ, (𝔼 y, d (p y)) = 𝔼 x, d x) :
    Fit ξ (fun y => f (p y)) (fun y => a (p y)) := by
  obtain ⟨γ, χ, hγ, hχ, he⟩ := h
  refine ⟨fun y => γ (p y), fun y => χ (p y), fun y => hγ _, fun y => hχ _, ?_⟩
  exact (hp (fun x => err (phase ∘ f x) (γ x) (χ x))).le.trans he

variable {F : ZMod M → ZMod M → ℝ} {v : ZMod M → ℝ}

theorem Fit.left (h : Fit ξ F v) :
    Fit ξ (fun p : ZMod M × ZMod M => F p.1) (fun p => v p.1) := by
  apply h.pull Prod.fst
  intro d
  rw [← univ_product_univ, expect_product]
  simp only [Fintype.expect_const]

theorem Fit.right (h : Fit ξ F v) :
    Fit ξ (fun p : ZMod M × ZMod M => F p.2) (fun p => v p.2) := by
  apply h.pull Prod.snd
  intro d
  rw [← univ_product_univ, expect_product]
  simp only [Fintype.expect_const]

theorem Fit.sum (h : Fit ξ F v) :
    Fit ξ (fun p : ZMod M × ZMod M => F (p.1 + p.2)) (fun p => v (p.1 + p.2)) := by
  apply h.pull (fun p : ZMod M × ZMod M => p.1 + p.2)
  intro d
  rw [← univ_product_univ, expect_product]
  have he (n : ZMod M) : (𝔼 m, d (n + m)) = 𝔼 m, d m :=
    Fintype.expect_equiv (Equiv.addLeft n) _ d (fun _ => rfl)
  simp only [he, Fintype.expect_const]

theorem Fit.step (h : Fit ξ F v) :
    Fit ξ (fun n => F (n + 1)) (fun n => v (n + 1)) :=
  h.pull (fun n => n + 1) fun d => Fintype.expect_equiv (Equiv.addRight 1) _ d (fun _ => rfl)

/-- Transport a comparison of fitted tables to a count of rejected frequency equations. -/
theorem compare {n : ℕ} (hn : n ≤ 7) (f : Fin n → X → ZMod M → ℝ)
    (v : Fin n → X → ℝ) (hfit : ∀ i, Fit ξ (f i) (v i))
    (hcheck : (𝔼 x, 𝔼 t, bad (Near (10 * delta) (∑ i, f i x t))) ≤ ξ)
    (P : X → Prop) (hp : ∀ x, (((∑ i, v i x : ℝ) : Phase) = 0) → P x) :
    (failures P : ℝ) ≤ 200 * (q ξ)^2 * Fintype.card X := by
  unfold Fit at hfit
  choose γ χ hγ hχ he using hfit
  have hh := seven_factor (fun x i => f i x) (fun x i => γ i x) (fun x i => χ i x)
    (ξ := ξ) (by rwa [Fintype.card_fin]) (fun x i => hγ i x) he hcheck
  let R := fun x => (∑ i, χ i x) = 0
  have hm : failures P ≤ failures R := by
    apply failures_mono
    intro x hx
    apply hp
    rw [← phase_mod_one, phase_sum]
    have ht := DFunLike.congr_fun hx (1 : ZMod M)
    simpa only [AddChar.sum_apply, AddChar.zero_apply, hχ] using ht
  have hpos : 0 < (Fintype.card X : ℝ) := by positivity
  rw [Fintype.expect_eq_sum_div_card, div_le_iff₀ hpos] at hh
  have hsum : (failures R : ℝ) = ∑ x, bad (R x) := by
    simp only [failures, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      ite_not, bad]
  exact (Nat.cast_le.mpr hm).trans (hsum.le.trans hh)

theorem three (hf : Fit ξ f a) (hg : Fit ξ g b) (hl : Fit ξ l c)
    (hcheck : (𝔼 x, 𝔼 t, bad (Near (10 * delta) (f x t - g x t - l x t))) ≤ ξ)
    (P : X → Prop) (hp : ∀ x, ((a x - b x - c x : ℝ) : Phase) = 0 → P x) :
    (failures P : ℝ) ≤ 200 * (q ξ)^2 * Fintype.card X := by
  refine compare (n := 3) (M := M) (by decide)
    ![f, fun x t => -g x t, fun x t => -l x t] ![a, fun x => -b x, fun x => -c x]
    ?_ ?_ P ?_
  · intro i
    fin_cases i
    · exact hf
    · exact hg.neg
    · exact hl.neg
  · simpa [Fin.sum_univ_three, sub_eq_add_neg] using hcheck
  · simpa [Fin.sum_univ_three, sub_eq_add_neg] using hp

/-- The constant zero is a legitimate dummy factor. -/
theorem zeroFit : ScalarFit ξ (fun _ : ZMod M => 0) 0 := by
  refine ⟨by norm_num, 1, 0, norm_one, by simp [phase], ?_⟩
  simpa [err, phase] using sq_nonneg (2 * q ξ)

variable {W : ZMod M → ℝ} {w : ℝ}

theorem signed (h : ScalarFit ξ W w) (d : X → ℤ) (hd : ∀ x, -1 ≤ d x ∧ d x ≤ 1) :
    Fit ξ (fun x t => (d x : ℝ) * W t) (fun x => (d x : ℝ) * w) := by
  have ht (x : X) : ScalarFit ξ (fun t => (d x : ℝ) * W t) ((d x : ℝ) * w) := by
    have hx := hd x
    rcases (show d x = -1 ∨ d x = 0 ∨ d x = 1 by omega) with e|e|e
    · simpa [e] using h.neg
    · simpa [e] using (zeroFit (M := M) (ξ := ξ))
    · simpa [e] using h
  choose γ χ hγ hχ he using fun x => (ht x).2
  refine ⟨γ, χ, hγ, hχ, ?_⟩
  exact (expect_le_expect (s := univ) fun x _ => he x).trans_eq (Fintype.expect_const _)

def InRange (k : ℤ × ℤ) : Prop :=
  -2 ≤ k.1 ∧ k.1 ≤ 2 ∧ -2 ≤ k.2 ∧ k.2 ≤ 2

def half (k : ℤ) : ℤ := k / 2

theorem splitSigned (h : ScalarFit ξ W w) (d : X → ℤ) (hd : ∀ x, -2 ≤ d x ∧ d x ≤ 2) :
    Fit ξ (fun x t => (half (d x) : ℝ) * W t) (fun x => (half (d x) : ℝ) * w) ∧
    Fit ξ (fun x t => ((d x - half (d x) : ℤ) : ℝ) * W t)
      (fun x => ((d x - half (d x) : ℤ) : ℝ) * w) := by
  exact ⟨signed h (fun x => half (d x)) (fun x => by have := hd x; simp only [half]; omega),
    signed h (fun x => d x - half (d x)) (fun x => by have := hd x; simp only [half]; omega)⟩

theorem Fit.zero : Fit ξ (fun _ : X => fun _ : ZMod M => 0) (fun _ => 0) :=
  scalar_const zeroFit

theorem expand (a b c r s : ℝ) (k : ℤ × ℤ) :
    a + -b + -c + (half k.1 : ℝ) * r + ((k.1 - half k.1 : ℤ) : ℝ) * r +
      -((half k.2 : ℝ) * s) + -(((k.2 - half k.2 : ℤ) : ℝ) * s) =
      a - b - c - (-(k.1 : ℝ) * r + (k.2 : ℝ) * s) := by
  push_cast
  ring

set_option maxHeartbeats 800000 in
/-- Carry coefficients may depend on the base. Their two signed copies do
not need to be independent of the slice or of one another. -/
theorem seven {U : ZMod M → ℝ} {u : ℝ}
    (hf : Fit ξ f a) (hg : Fit ξ g b) (hl : Fit ξ l c)
    (hW : ScalarFit ξ W w) (hU : ScalarFit ξ U u)
    (d : X → ℤ × ℤ) (hd : ∀ x, InRange (d x))
    (hcheck : (𝔼 x, 𝔼 t, bad (Near (10 * delta) (f x t - g x t - l x t -
      (-((d x).1 : ℝ) * W t + ((d x).2 : ℝ) * U t)))) ≤ ξ)
    (P : X → Prop) (hp : ∀ x, ((a x - b x - c x -
      (-((d x).1 : ℝ) * w + ((d x).2 : ℝ) * u) : ℝ) : Phase) = 0 → P x) :
    (failures P : ℝ) ≤ 200 * (q ξ)^2 * Fintype.card X := by
  obtain ⟨h₁,h₂⟩ := splitSigned hW (fun x => (d x).1) (fun x => ⟨(hd x).1,(hd x).2.1⟩)
  obtain ⟨h₃,h₄⟩ := splitSigned hU (fun x => (d x).2) (fun x => (hd x).2.2)
  refine compare (n := 7) (M := M) (by decide)
    ![f, fun x t => -g x t, fun x t => -l x t,
      fun x t => (half (d x).1 : ℝ) * W t,
      fun x t => (((d x).1 - half (d x).1 : ℤ) : ℝ) * W t,
      fun x t => -((half (d x).2 : ℝ) * U t),
      fun x t => -((((d x).2 - half (d x).2 : ℤ) : ℝ) * U t)]
    ![a, fun x => -b x, fun x => -c x,
      fun x => (half (d x).1 : ℝ) * w,
      fun x => (((d x).1 - half (d x).1 : ℤ) : ℝ) * w,
      fun x => -((half (d x).2 : ℝ) * u),
      fun x => -((((d x).2 - half (d x).2 : ℤ) : ℝ) * u)]
    ?_ ?_ P ?_
  · intro i
    fin_cases i
    · exact hf
    · exact hg.neg
    · exact hl.neg
    · exact h₁
    · exact h₂
    · exact h₃.neg
    · exact h₄.neg
  · simp only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero, ← add_assoc, expand]
    exact hcheck
  · simp only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero, ← add_assoc, expand]
    exact hp

end LinearTest.GateFit

import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sampling from finite row supports

The real-valued tests below can in particular be conditional rejection probabilities.
Each sampler is chosen *before* the test, so the guarantees hold simultaneously for
all strategies. The finite equivalences express the law of uniform bits. This file
does not certify execution time for building the lists.
-/
noncomputable section
namespace PZK.Sampling
open Finset
open scoped BigOperators

abbrev Tape (k : ℕ) := Fin k → Bool

theorem tape_card (k : ℕ) : Fintype.card (Tape k) = 2^k := by
  simp [Tape, Fintype.card_fun]

section Fair
variable {R : Type*} [Fintype R]

/-- Use exactly the prescribed number of slots for each row. -/
theorem realize (k : ℕ) (w : R → ℕ) (hw : ∑ r, w r = 2^k) (hp : ∀ r, 0 < w r) :
    ∃ draw : Tape k → R, Function.Surjective draw ∧
      ∀ f : R → ℝ, (2:ℝ)^k * (𝔼 b, f (draw b)) = ∑ r, (w r : ℝ) * f r := by
  let e : Tape k ≃ (Σ r, Fin (w r)) := Fintype.equivOfCardEq (by
    simp only [tape_card, Fintype.card_sigma, Fintype.card_fin, hw])
  refine ⟨fun b => (e b).1, ?_, ?_⟩
  · intro r
    exact ⟨e.symm ⟨r, ⟨0, hp r⟩⟩, by simp⟩
  · intro f
    have hc : (2:ℝ)^k = Fintype.card (Tape k) := by simp [tape_card]
    rw [hc, Fintype.card_mul_expect, Fintype.sum_equiv e _
      (fun p => f p.1) (fun _ => rfl), Fintype.sum_sigma]
    simp

/-- Round the probabilities upwards, assigning any unused slots to one
distinguished row. Here the support type contains only positive-mass rows. -/
theorem round_counts [Nonempty R] (p : R → ℝ) (hp : ∀ r, 0 < p r)
    (hn : ∑ r, p r = 1) (T : ℕ) (hT : Fintype.card R ≤ T) :
    ∃ w : R → ℕ, (∑ r, w r) = 2*T ∧ (∀ r, 0 < w r) ∧
      ∀ r, T * p r ≤ (w r : ℝ) := by
  classical
  have hT' : 0 < (T:ℝ) := by exact_mod_cast (Fintype.card_pos.trans_le hT)
  let a (r : R) : ℕ := ⌈(T:ℝ) * p r⌉₊
  have hb : (∑ r, a r) ≤ 2*T := by
    have hb' : ∑ r, (a r : ℝ) ≤ (2:ℝ) * T := by
      calc
        _ ≤ ∑ r, ((T:ℝ) * p r + 1) := sum_le_sum fun r _ =>
          (Nat.ceil_lt_add_one (mul_pos hT' (hp r)).le).le
        _ = (T:ℝ) + Fintype.card R := by rw [sum_add_distrib, ← mul_sum, hn]; simp
        _ ≤ 2 * (T:ℝ) := by
          rw [two_mul]
          exact add_le_add le_rfl (by exact_mod_cast hT)
    exact_mod_cast hb'
  let r₀ := Classical.arbitrary R
  let w (r : R) := a r + if r = r₀ then 2*T - ∑ i, a i else 0
  have hle (r : R) : T * p r ≤ (w r : ℝ) := by
    have ha : a r ≤ w r := Nat.le_add_right _ _
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr ha)
  refine ⟨w, ?_, fun r => ?_, hle⟩
  · simp only [w, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
    omega
  · exact Nat.cast_pos.mp ((mul_pos hT' (hp r)).trans_le (hle r))

/-- Lemma 9.3, at the level of arbitrary nonnegative row costs.
One further field of two bits suffices for the incidence (see 'incident'). -/
theorem fair_row_sampler [Nonempty R] (p : R → ℝ) (hp : ∀ r, 0 < p r)
    (hn : ∑ r, p r = 1) :
    ∃ draw : Tape (Nat.clog 2 (Fintype.card R) + 1) → R, Function.Surjective draw ∧
      ∀ f : R → ℝ, (∀ r, 0 ≤ f r) →
        (∑ r, p r * f r) / 2 ≤ (𝔼 b, f (draw b)) ∧
        ((∑ r, p r * f r) = 0 → (𝔼 b, f (draw b)) = 0) := by
  let k := Nat.clog 2 (Fintype.card R)
  obtain ⟨w, hw, hwpos, hge⟩ := round_counts p hp hn (2^k)
    (Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) _)
  obtain ⟨draw, hd, he⟩ := realize (k+1) w (hw.trans (pow_succ' 2 k).symm) hwpos
  refine ⟨draw, hd, fun f hf => ⟨?_, ?_⟩⟩
  · have h : (2:ℝ)^k * (∑ r, p r * f r) ≤ (2:ℝ)^(k+1) * (𝔼 b, f (draw b)) := by
      rw [he, mul_sum]
      refine sum_le_sum fun r _ => ?_
      rw [← mul_assoc]
      have h' : (2:ℝ)^k * p r ≤ (w r : ℝ) := by simpa using hge r
      exact mul_le_mul_of_nonneg_right h' (hf r)
    rw [pow_succ, mul_assoc] at h
    have h' := le_of_mul_le_mul_left h (by positivity : (0:ℝ) < 2^k)
    linarith
  · intro hz
    have hm := (sum_eq_zero_iff_of_nonneg
      (fun r _ => mul_nonneg (hp r).le (hf r))).mp hz
    have hf' (r : R) : f r = 0 := (mul_eq_zero.mp (hm r (mem_univ r))).resolve_left (hp r).ne'
    simp [hf']

/-- Two further independent bits give a uniform port in either permitted arity. -/
theorem incident (n : ℕ) (h : n = 1 ∨ n = 4) :
    ∃ port : Tape 2 → Fin n, ∀ f : Fin n → ℝ, (𝔼 b, f (port b)) = 𝔼 i, f i := by
  rcases h with rfl | rfl
  · refine ⟨fun _ => 0, ?_⟩
    intro f
    have hf : (fun i : Fin 1 => f i) = fun _ => f 0 :=
      funext fun i => congrArg f (Subsingleton.elim i 0)
    rw [Fintype.expect_const, hf, Fintype.expect_const]
  · let e : Tape 2 ≃ Fin 4 := Fintype.equivOfCardEq (by rw [tape_card, Fintype.card_fin]; decide)
    exact ⟨e, fun f => Fintype.expect_equiv e _ _ (fun _ => rfl)⟩

/-- Opposite directions of a finite bit split preserve the product law. -/
def split (k l : ℕ) : Tape (k+l) ≃ Tape k × Tape l :=
  Fintype.equivOfCardEq (by simp only [Fintype.card_prod, tape_card, pow_add])

theorem split_mean (k l : ℕ) (f : Tape k → Tape l → ℝ) :
    (𝔼 b, f (split k l b).1 (split k l b).2) = 𝔼 x, 𝔼 y, f x y := by
  refine (Fintype.expect_equiv (split k l) _ (fun p => f p.1 p.2) (fun _ => rfl)).trans ?_
  rw [← univ_product_univ, expect_product]

/-- Section 10.1. An extra singleton ('none') consumes every spare slot.
Each ordinary row receives exactly one slot, even if its equation is repeated. -/
theorem block_sampler (B : Type*) [Fintype B] (hs : Fintype.card B ≤ 210) :
    ∃ draw : Tape 8 → Option B, Function.Surjective draw ∧
      ∀ f : Option B → ℝ, 256 * (𝔼 b, f (draw b)) =
        ((256 - Fintype.card B : ℕ) : ℝ) * f none + ∑ i, f (some i) := by
  let w : Option B → ℕ := fun b => b.elim (256 - Fintype.card B) (fun _ => 1)
  have h : ∑ b, w b = 2^8 := by
    rw [Fintype.sum_option]
    simp [w]
    omega
  have hp : ∀ b, 0 < w b := by
    rintro (_|b)
    · change 0 < 256 - Fintype.card B
      omega
    · exact Nat.zero_lt_one
  obtain ⟨draw, hd, he⟩ := realize 8 w h hp
  refine ⟨draw, hd, fun f => ?_⟩
  have hi := he f
  rw [Fintype.sum_option] at hi
  norm_num [w] at hi
  exact hi

end Fair
variable {R : Type*} (B : R → Type*) [∀ r, Fintype (B r)]

/-- All private block rows have distinct names. The singleton has one global name. -/
abbrev NewRow := Option (Σ r, B r)

def delta (f : NewRow B → ℝ) (r : R) := f none + ∑ i : B r, f (some ⟨r,i⟩)

/-- The exact unconditional law induced by §10.1. For each original row,
reserve one of 256 slots for each private row and all the rest for the pin. -/
def ExactSlots {k : ℕ} (base : Tape k → R) (draw : Tape (k+8) → NewRow B) : Prop :=
  ∀ f : NewRow B → ℝ, (𝔼 b, f (draw b)) = 𝔼 a,
    (((256 - Fintype.card (B (base a)) : ℕ) : ℝ) * f none +
       ∑ i : B (base a), f (some ⟨base a,i⟩)) / 256

/-- Equation (203), with one sampler for all nonnegative conditional losses.
The original random tape is concatenated with eight fair bits. -/
theorem blocks (hs : ∀ r, Fintype.card (B r) ≤ 210)
    {k : ℕ} (base : Tape k → R) (hb : Function.Surjective base) :
    ∃ draw : Tape (k+8) → NewRow B, Function.Surjective draw ∧
      (∀ f : NewRow B → ℝ, (∀ i, 0 ≤ f i) →
        (𝔼 b, delta B f (base b)) ≤ 256 * (𝔼 b, f (draw b))) ∧
      ExactSlots B base draw := by
  choose d hd he using fun r => block_sampler (B r) (hs r)
  let out (r : R) (c : Tape 8) : NewRow B := (d r c).map (Sigma.mk r)
  refine ⟨fun b => out (base (split k 8 b).1) (split k 8 b).2, ?_, ?_, ?_⟩
  · rintro (_|⟨r,i⟩)
    · let a : Tape k := fun _ => false
      obtain ⟨c,hc⟩ := hd (base a) none
      exact ⟨(split k 8).symm (a,c), by simp [out,hc]⟩
    · obtain ⟨a,ha⟩ := hb r
      subst r
      obtain ⟨c,hc⟩ := hd (base a) (some i)
      exact ⟨(split k 8).symm (a,c), by simp [out,hc]⟩
  · intro f hf
    rw [split_mean k 8 (fun a c => f (out (base a) c)), mul_expect]
    refine expect_le_expect (s := univ) fun a _ => ?_
    have ht := he (base a) (fun o => f (o.map (Sigma.mk (base a))))
    change 256 * (𝔼 c, f (out (base a) c)) = _ at ht
    rw [ht]
    have hc : (1:ℝ) ≤ ((256 - Fintype.card (B (base a)) : ℕ) : ℝ) := by
      have := hs (base a)
      exact_mod_cast (show 1 ≤ 256 - Fintype.card (B (base a)) by omega)
    exact add_le_add (le_mul_of_one_le_left (hf none) hc) le_rfl
  · intro f
    rw [split_mean k 8 (fun a c => f (out (base a) c))]
    refine expect_congr rfl fun a _ => ?_
    rw [eq_div_iff (by norm_num : (256:ℝ) ≠ 0), mul_comm]
    exact he (base a) (fun o => f (o.map (Sigma.mk (base a))))

end PZK.Sampling

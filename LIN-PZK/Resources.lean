import BlockGame
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
## Communication and random bits in (198)

Names are fixed-length binary indices starting at zero. Width is bounded
separately from question length. We count both incidence bits, even on pins.
-/
noncomputable section
namespace PZK
open LinearTest.Game Blocks
open scoped Classical

abbrev Word := List Bool
abbrev Family := Word → LCS
abbrev Language := Word → Prop

def qA (G : LCS) := Nat.clog 2 G.rows
def qB (G : LCS) := Nat.clog 2 G.vars
def question (G : LCS) := max (qA G) (qB G)
def cost (G : LCS) := max (question G) (G.tape + 2)
def supp (G : LCS) := Fintype.card (Support G)
def bits (n : ℕ) := Real.logb 2 n
def scale (n : ℕ) : ℝ := n / bits n
def sharp (n : ℕ) := bits n - Real.logb 2 (bits n)

def LogQuestions (F : Family) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ x : Word, 2 ≤ x.length →
    (question (F x) : ℝ) ≤ K * bits (x.length + 2)

def Sparse (F : Family) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ x : Word, 2 ≤ x.length →
    (supp (F x) : ℝ) ≤ K * scale x.length

/-- Full list sizes are upper bounds for the two supports. In the output
construction we also prove that every listed name is used. -/
structure Sharp (F : Family) : Prop where
  length : ∃ D : ℝ, ∀ x : Word, 2 ≤ x.length → (cost (F x) : ℝ) ≤ sharp x.length + D
  size : ∃ K : ℝ, 0 < K ∧ ∀ x : Word, 2 ≤ x.length →
    ((F x).rows : ℝ) ≤ K * scale x.length ∧ ((F x).vars : ℝ) ≤ K * scale x.length

theorem supp_pos (G : LCS) : 0 < supp G := by
  haveI : Nonempty (Support G) := ⟨base G fun _ => false⟩
  exact Fintype.card_pos

theorem bits_one {n : ℕ} (h : 2 ≤ n) : 1 ≤ bits n := by
  have hn : (2:ℝ) ≤ n := by exact_mod_cast h
  exact (Real.logb_self_eq_one (show (1:ℝ) < 2 by norm_num)).symm.trans_le
    (Real.logb_le_logb_of_le (by norm_num) (by norm_num) hn)

theorem Sharp.log {F : Family} (h : Sharp F) : LogQuestions F := by
  obtain ⟨D,hD⟩ := h.length
  refine ⟨1 + |D|, by positivity, fun x hx => ?_⟩
  have hn : 1 ≤ bits (x.length+2) := bits_one (by omega)
  have hd := Real.logb_nonneg (show (1:ℝ) < 2 by norm_num) (bits_one hx)
  have hu : bits x.length ≤ bits (x.length + 2) :=
    Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast (by omega : 0 < x.length))
      (by exact_mod_cast (by omega : x.length ≤ x.length+2))
  have hq : (question (F x) : ℝ) ≤ cost (F x) := Nat.cast_le.mpr (le_max_left _ _)
  have h₁ := hD x hx
  unfold sharp at h₁
  nlinarith [le_abs_self D, abs_nonneg D]

theorem small_names {m r : ℕ} (_hm : 0 < m) (hr : r ≤ 256*m) :
    Nat.clog 2 r ≤ Nat.clog 2 m + 8 := by
  apply (Nat.le_pow_iff_clog_le (by decide : 1 < (2:ℕ))).mp
  rw [pow_add, Nat.mul_comm]
  exact hr.trans (Nat.mul_le_mul_left 256 (Nat.le_pow_clog (by decide) _))

theorem block_bounds (G : LCS) (h : ArityFour G) :
    (game G h).rows ≤ 256 * supp G ∧ (game G h).vars ≤ 256 * supp G ∧
      question (game G h) ≤ Nat.clog 2 (supp G) + 8 ∧
      (game G h).tape + 2 = G.tape + 10 := by
  have hm := supp_pos G
  have hr : (game G h).rows ≤ 210 * supp G + 1 := game_rows G h
  have hv : (game G h).vars ≤ 230 * supp G + 1 := game_vars G h
  exact ⟨by omega, by omega, max_le (small_names hm (by omega)) (small_names hm (by omega)), rfl⟩

theorem clog_bound {n m : ℕ} {K : ℝ} (hn : 2 ≤ n) (hm : 0 < m) (hk : 0 < K)
    (hs : (m : ℝ) ≤ K * scale n) :
    (Nat.clog 2 m : ℝ) ≤ sharp n + Real.logb 2 K + 1 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn'' : 0 < bits n := lt_of_lt_of_le zero_lt_one (bits_one hn)
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hm'' : (0:ℝ) < m := by positivity
  have h := Real.logb_le_logb_of_le (show (1:ℝ) < 2 by norm_num) hm'' hs
  rw [scale, Real.logb_mul hk.ne' (div_pos hn' hn'').ne',
      Real.logb_div hn'.ne' hn''.ne'] at h
  have hc := Nat.ceil_lt_add_one (Real.logb_nonneg (show (1:ℝ) < 2 by norm_num) hm')
  have he : ⌈Real.logb 2 m⌉₊ = Nat.clog 2 m := by
    simpa using Real.natCeil_logb_natCast 2 m
  rw [he] at hc
  change bits m ≤ _ at h
  change (Nat.clog 2 m : ℝ) < bits m + 1 at hc
  unfold sharp
  unfold bits at *
  linarith

/-- After first resampling and then adding the five-share blocks the
row-and-incidence tape costs at most ⌈log₂ m⌉ + 11. -/
theorem sharp_of_counts {F G : Family} (hs : Sparse F)
    (count : ∀ x, (G x).rows ≤ 256 * supp (F x) ∧ (G x).vars ≤ 256 * supp (F x))
    (rand : ∀ x, (G x).tape + 2 ≤ Nat.clog 2 (supp (F x)) + 11) : Sharp G := by
  obtain ⟨K,hK,hs'⟩ := hs
  constructor
  · refine ⟨Real.logb 2 K + 12, fun x hx => ?_⟩
    have hm := supp_pos (F x)
    have hq : question (G x) ≤ Nat.clog 2 (supp (F x)) + 8 :=
      max_le (small_names hm (count x).1) (small_names hm (count x).2)
    have hd : cost (G x) ≤ Nat.clog 2 (supp (F x)) + 11 :=
      max_le (hq.trans (by omega)) (rand x)
    apply (Nat.cast_le (α := ℝ)).mpr hd |>.trans
    rw [Nat.cast_add, Nat.cast_ofNat]
    linarith only [clog_bound hx hm hK (hs' x hx)]
  · refine ⟨256*K, by positivity, fun x hx => ?_⟩
    rw [mul_assoc]
    have hle := mul_le_mul_of_nonneg_left (hs' x hx) (by norm_num : (0:ℝ) ≤ 256)
    exact ⟨le_trans (by exact_mod_cast (count x).1) hle,
           le_trans (by exact_mod_cast (count x).2) hle⟩
end PZK

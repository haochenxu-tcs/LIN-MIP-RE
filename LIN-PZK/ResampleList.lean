import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Nat.Log
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact integer resampling for Lemma 9.3

The input is a list with one row name for each equally likely tape.
The lookup works on names, retaining all their original multiplicities
in the integer ceiling calculation. Unassigned slots map to a fixed
member of the input list.
-/
namespace PZK.ResampleList
open Finset
open scoped BigOperators

variable {R : Type*} [DecidableEq R]

def bits (xs : List R) : ℕ := Nat.clog 2 xs.dedup.length + 1
def scale (xs : List R) : ℕ := 2 ^ Nat.clog 2 xs.dedup.length

def copies (xs : List R) (r : R) : ℕ :=
  (scale xs * xs.count r + (xs.length - 1)) / xs.length

def packed (xs : List R) : List R :=
  xs.dedup.flatMap (fun r => List.replicate (copies xs r) r)

def lookup (xs : List R) (defaultRow : R) (j : ℕ) : R :=
  (packed xs)[j]?.getD defaultRow

variable (xs : List R)

theorem slots : 2^(bits xs) = 2 * scale xs := pow_succ' _ _

theorem scale_pos : 0 < scale xs := Nat.pow_pos (by decide)

theorem copies_bounds (hx : 0 < xs.length) (r : R) :
    scale xs * xs.count r ≤ copies xs r * xs.length ∧
      copies xs r * xs.length ≤ scale xs * xs.count r + (xs.length - 1) := by
  let a := scale xs * xs.count r + (xs.length - 1)
  have hm := Nat.mod_lt a hx
  have he := Nat.mod_add_div a xs.length
  change a % xs.length + xs.length * copies xs r = scale xs * xs.count r + (xs.length - 1) at he
  rw [Nat.mul_comm xs.length] at he
  omega

theorem packed_length : (packed xs).length = ∑ r ∈ xs.toFinset, copies xs r := by
  simp only [packed,List.length_flatMap,List.length_replicate]
  rfl

theorem packed_bound (hx : 0 < xs.length) : (packed xs).length ≤ 2 * scale xs := by
  have hs : xs.toFinset.card ≤ scale xs := by
    rw [List.card_toFinset]
    exact Nat.le_pow_clog (by decide) _
  apply Nat.le_of_mul_le_mul_right _ hx
  rw [packed_length, sum_mul]
  calc
    _ ≤ ∑ r ∈ xs.toFinset, (scale xs * xs.count r + (xs.length - 1)) :=
      sum_le_sum fun r _ => (copies_bounds xs hx r).2
    _ = scale xs * xs.length + xs.toFinset.card * (xs.length - 1) := by
      rw [sum_add_distrib,← mul_sum,List.sum_toFinset_count_eq_length,sum_const,smul_eq_mul]
    _ ≤ scale xs * xs.length + scale xs * xs.length :=
      Nat.add_le_add_left (Nat.mul_le_mul hs (Nat.sub_le _ _)) _
    _ = _ := by ring

theorem copies_pos {r : R} (hr : r ∈ xs) : 0 < copies xs r := by
  have h := (Nat.mul_pos (scale_pos xs) (List.count_pos_iff.mpr hr)).trans_le
    (copies_bounds xs (List.length_pos_of_mem hr) r).1
  exact Nat.pos_of_ne_zero (fun he => by rw [he,Nat.zero_mul] at h; omega)

theorem mem_packed (r : R) : r ∈ packed xs ↔ r ∈ xs := by
  rw [packed,List.mem_flatMap]
  constructor
  · rintro ⟨a,ha,hm⟩
    rw [(List.mem_replicate.mp hm).2]
    exact List.mem_dedup.mp ha
  · intro hr
    exact ⟨r,List.mem_dedup.mpr hr,List.mem_replicate.mpr ⟨(copies_pos xs hr).ne',rfl⟩⟩

variable (d : R)

theorem lookup_mem (hd : d ∈ xs) (j : ℕ) : lookup xs d j ∈ xs := by
  unfold lookup
  by_cases hj : j < (packed xs).length
  · rw [List.getElem?_eq_getElem hj]
    exact (mem_packed xs _).mp (List.getElem_mem hj)
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hj)]
    exact hd

/-- The available binary indices hit exactly the original row names. -/
theorem support (hd : d ∈ xs) (r : R) :
    (∃ j : Fin (2 ^ bits xs), lookup xs d j.val = r) ↔ r ∈ xs := by
  constructor
  · rintro ⟨j,rfl⟩
    exact lookup_mem xs d hd _
  · intro hr
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp ((mem_packed xs _).mpr hr)
    have hs := (packed_bound xs (List.length_pos_of_mem hd)).trans_eq (slots xs).symm
    exact ⟨⟨i,hi.trans_le hs⟩,by simp only [lookup,List.getElem?_eq_getElem hi]; exact he⟩

theorem packed_sum (f : R → ℝ) :
    ((packed xs).map f).sum = ∑ r ∈ xs.toFinset, (copies xs r : ℝ) * f r := by
  rw [packed,List.map_flatMap]
  simp only [List.map_replicate,List.flatMap_def,List.sum_flatten,
    List.map_map,Function.comp_def,List.sum_replicate,nsmul_eq_mul]
  rfl

/-- Exact mass formula, including the unallocated slots assigned to d. -/
theorem lookup_sum (hx : 0 < xs.length) (f : R → ℝ) :
    (∑ j : Fin (2 ^ bits xs), f (lookup xs d j.val)) =
      (∑ r ∈ xs.toFinset, (copies xs r : ℝ) * f r) +
      ((2 ^ bits xs - (packed xs).length : ℕ) : ℝ) * f d := by
  let g := fun j => f (lookup xs d j)
  let n := (packed xs).length
  have hn : n ≤ 2 ^ bits xs := (packed_bound xs hx).trans_eq (slots xs).symm
  have ha : (∑ i ∈ range n, g i) = ((packed xs).map f).sum := by
    rw [← Fin.sum_univ_eq_sum_range g]
    conv_rhs => rw [← List.ofFn_get (packed xs),List.map_ofFn,List.sum_ofFn]
    exact sum_congr rfl fun i _ => by
      simp only [g,lookup,List.getElem?_eq_getElem i.isLt]
      rfl
  have hb (j : ℕ) : g (n+j) = f d := by
    simp only [g,lookup,List.getElem?_eq_none (show (packed xs).length ≤ n+j from
      Nat.le_add_right _ _)]
    rfl
  rw [Fin.sum_univ_eq_sum_range g]
  calc
    _ = ∑ i ∈ range (n + (2^bits xs-n)), g i := by rw [Nat.add_sub_of_le hn]
    _ = _ := by rw [sum_range_add,ha,packed_sum]; simp only [hb,sum_const,card_range,nsmul_eq_mul,n]

/-- The average cost of a uniformly selected binary index is at least
half the original average. Every zero-cost strategy remains perfect. -/
theorem guarantee (hd : d ∈ xs) (f : R → ℝ) (hf : ∀ r ∈ xs, 0 ≤ f r) :
    ((xs.map f).sum / xs.length) / 2 ≤ (𝔼 i : Fin (2 ^ bits xs), f (lookup xs d i.val)) ∧
      ((xs.map f).sum / xs.length = 0 →
        (𝔼 i : Fin (2 ^ bits xs), f (lookup xs d i.val)) = 0) := by
  have hx := List.length_pos_of_mem hd
  have hx' : 0 < (xs.length:ℝ) := Nat.cast_pos.mpr hx
  have hcnt (r : R) (hr : r ∈ xs.toFinset) : 0 < (xs.count r : ℝ) :=
    Nat.cast_pos.mpr (List.count_pos_iff.mpr (List.mem_toFinset.mp hr))
  constructor
  · have hmul :
        (scale xs : ℝ) * (xs.map f).sum ≤
          (xs.length:ℝ) * ∑ j : Fin (2 ^ bits xs), f (lookup xs d j.val) := by
      rw [lookup_sum xs d hx, sum_list_map_count, mul_sum,mul_add,mul_sum]
      apply le_add_of_le_of_nonneg _ (mul_nonneg hx'.le
        (mul_nonneg (Nat.cast_nonneg _) (hf d hd)))
      refine sum_le_sum fun r hr => ?_
      rw [nsmul_eq_mul,← mul_assoc,← mul_assoc, mul_comm (xs.length:ℝ)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (copies_bounds xs hx r).1)
        (hf _ (List.mem_toFinset.mp hr))
    have hs : 0 < ((2 ^ bits xs : ℕ):ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
    rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin,div_div,
      div_le_div_iff₀ (mul_pos hx' (by norm_num)) hs]
    conv_lhs => rw [slots,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [hmul]
  · intro hz
    have hz' := (div_eq_zero_iff.mp hz).resolve_right hx'.ne'
    rw [sum_list_map_count] at hz'
    simp only [nsmul_eq_mul] at hz'
    have hn := (sum_eq_zero_iff_of_nonneg (fun r h =>
      mul_nonneg (hcnt r h).le (hf _ (List.mem_toFinset.mp h)))).mp hz'
    have hf' (i : Fin (2 ^ bits xs)) : f (lookup xs d i.val) = 0 := by
      have hi := List.mem_toFinset.mpr (lookup_mem xs d hd i.val)
      exact (mul_eq_zero.mp (hn _ hi)).resolve_left (hcnt _ hi).ne'
    simp only [hf',Fintype.expect_const]

end PZK.ResampleList

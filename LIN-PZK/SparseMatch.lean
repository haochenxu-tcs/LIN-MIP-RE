import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sparse external products in Definition 4.10(iv) and Lemma 6.5

Addresses may repeat. The two maps sending the list index to the
right factor and the product must each be injective. The greedy
algorithm below uses the first admissible element in the supplied
enumeration and stores the previous factors and products.
-/

namespace PZK.SparseMatch
open Finset
open scoped BigOperators

variable {F : Type*} {N : ℕ}

section Averages
variable [Fintype F] [Group F]

/-- Each right factor, or product, has average cost at most 168 times
the uniform cost on the group. -/
theorem density (k : Fin N → F) (hk : Function.Injective k)
    (hc : Fintype.card F = 168 * N) (f : F → ℝ) (hf : ∀ t, 0 ≤ f t) :
    (𝔼 i, f (k i)) ≤ 168 * (𝔼 t, f t) := by
  classical
  have hn : 0 < N := by
    have := Fintype.card_pos (α := F)
    omega
  have hs : (∑ i, f (k i)) ≤ ∑ t, f t := by
    rw [← sum_image (f := f) hk.injOn]
    exact sum_le_univ_sum_of_nonneg hf
  rw [← Fintype.card_mul_expect, ← Fintype.card_mul_expect, Fintype.card_fin, hc,
    Nat.cast_mul, Nat.cast_ofNat, mul_comm (168:ℝ), mul_assoc] at hs
  exact le_of_mul_le_mul_left hs (Nat.cast_pos.mpr hn)

/-- The two error terms in the final paragraph of §6.4. The same bound
applies to every address list with the same ambient function. -/
theorem transfer (h k : Fin N → F)
    (hk : Function.Injective k) (hp : Function.Injective (fun i => h i * k i))
    (hc : Fintype.card F = 168 * N) (f : F → ℝ) (hf : ∀ t, 0 ≤ f t) :
    (𝔼 i, (f (k i) + f (h i * k i))) ≤ 336 * (𝔼 t, f t) := by
  rw [expect_add_distrib]
  linarith only [density k hk hc f hf, density (fun i => h i * k i) hp hc f hf]

/-- An equivalent way to cancel the common factor in §6.4 is to use an
independent uniform reference point instead of a vector-valued mean.
The resulting bound needs only the norm triangle inequality. -/
theorem variation (h k : Fin N → F)
    (hk : Function.Injective k) (hp : Function.Injective (fun i => h i * k i))
    (hc : Fintype.card F = 168 * N) {E : Type*} [NormedAddCommGroup E] (A : F → E) :
    (𝔼 i, ‖A (h i * k i) - A (k i)‖^2) ≤ 672 * (𝔼 u, 𝔼 t, ‖A u - A t‖^2) := by
  let left := 𝔼 i, ‖A (h i * k i) - A (k i)‖^2
  have each (u : F) : left ≤ 672 * (𝔼 t, ‖A u - A t‖^2) := by
    let f (t : F) := ‖A u - A t‖^2
    calc
      _ ≤ 𝔼 i, 2 * (f (k i) + f (h i * k i)) := by
        refine expect_le_expect (s := univ) fun i _ => ?_
        have ht : ‖A (h i * k i) - A (k i)‖ ≤
            ‖A u - A (k i)‖ + ‖A u - A (h i * k i)‖ := by
          rw [norm_sub_rev (A u) (A (h i * k i)),add_comm]
          simpa only [dist_eq_norm] using dist_triangle (A (h i * k i)) (A u) (A (k i))
        exact (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans add_sq_le
      _ = 2 * (𝔼 i, (f (k i) + f (h i * k i))) := by rw [mul_expect]
      _ ≤ 2 * (336 * (𝔼 t, f t)) := mul_le_mul_of_nonneg_left
        (transfer h k hk hp hc f (fun _ => sq_nonneg _)) (by norm_num)
      _ = _ := by unfold f; ring
  have hu := expect_le_expect (s := univ) (fun u _ => each u)
  rw [Fintype.expect_const, ← mul_expect] at hu
  exact hu

end Averages

section Greedy
variable [Group F] [DecidableEq F]

/-- Past pairs are stored as (right factor, product), newest first. -/
def forbidden (a : F) (past : List (F × F)) : List F :=
  past.map Prod.fst ++ past.map (fun p => a⁻¹ * p.2)

/-- Scan the fixed enumeration from the beginning.  Under the size
hypothesis proved below, the default is never used. -/
def first (enum bad : List F) : F :=
  (enum.find? (fun x => decide (x ∉ bad))).getD 1

/-- Compute a prefix by a single pass. Each update uses the previous list
once, without recomputing it separately for each candidate. -/
def history (enum : List F) (h : Fin N → F) : ℕ → List (F × F)
  | 0 => []
  | n+1 =>
    let past := history enum h n
    if hi : n < N then
      let a := h ⟨n,hi⟩
      let x := first enum (forbidden a past)
      (x, a*x) :: past
    else past

def factor (enum : List F) (h : Fin N → F) (i : Fin N) : F :=
  first enum (forbidden (h i) (history enum h i.val))

variable (enum : List F) (h : Fin N → F)

theorem history_step (i : Fin N) :
    history enum h (i.val+1) =
      (factor enum h i, h i * factor enum h i) :: history enum h i.val := by
  rw [history]
  simp only [dif_pos i.isLt,factor]

theorem history_length {n : ℕ} (hn : n ≤ N) : (history enum h n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [history_step enum h (⟨n,hn⟩ : Fin N), List.length_cons, ih (by omega)]

theorem forbidden_length (i : Fin N) :
    (forbidden (h i) (history enum h i.val)).length = 2*i.val := by
  rw [forbidden,List.length_append,List.length_map,List.length_map,
    history_length enum h i.isLt.le,two_mul]

theorem history_mem (i : Fin N) {n : ℕ} (hn : i.val < n) :
    (factor enum h i, h i * factor enum h i) ∈ history enum h n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : i.val = n
    · subst n
      rw [history_step]
      exact List.mem_cons_self
    · have hm := ih (by omega)
      rw [history]
      dsimp only
      split
      · exact List.mem_cons_of_mem _ hm
      · exact hm

variable [Fintype F]

/-- No fallback occurs. The prefix of the enumeration before the chosen
element consists entirely of forbidden candidates. -/
theorem first_spec (hall : ∀ x, x ∈ enum) (bad : List F)
    (hs : bad.length < Fintype.card F) :
    first enum bad ∉ bad ∧
      ∃ l r, enum = l ++ first enum bad :: r ∧ ∀ x ∈ l, x ∈ bad := by
  have ex : ∃ x : F, x ∉ bad := by
    by_contra! hn
    have hu : (univ : Finset F) ⊆ bad.toFinset :=
      fun x _ => List.mem_toFinset.mpr (hn x)
    have hle := (card_le_card hu).trans (List.toFinset_card_le _)
    rw [card_univ] at hle
    exact (not_le.mpr hs) hle
  unfold first
  cases hh : enum.find? (fun x => decide (x ∉ bad)) with
  | none =>
    obtain ⟨x,hx⟩ := ex
    exact (List.find?_eq_none.mp hh x (hall x) (decide_eq_true hx)).elim
  | some x =>
    obtain ⟨hx,l,r,he,hl⟩ := List.find?_eq_some_iff_append.mp hh
    refine ⟨of_decide_eq_true hx,l,r,he,?_⟩
    simpa using hl

theorem available (hall : ∀ x, x ∈ enum) (j : Fin N)
    (hj : 2*j.val < Fintype.card F) :
    factor enum h j ∉ forbidden (h j) (history enum h j.val) :=
  (first_spec enum hall _ ((forbidden_length enum h j).trans_lt hj)).1

theorem no_reuse (hall : ∀ x, x ∈ enum) {i j : Fin N}
    (hij : i < j) (hj : 2*j.val < Fintype.card F) :
    factor enum h i ≠ factor enum h j ∧
      h i * factor enum h i ≠ h j * factor enum h j := by
  have hf := available enum h hall j hj
  have hm := history_mem enum h i (n := j.val) hij
  constructor
  · intro he
    exact hf (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨_,hm,he⟩)))
  · intro he
    refine hf (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨_,hm,?_⟩)))
    change (h j)⁻¹ * (h i * factor enum h i) = _
    rw [he,inv_mul_cancel_left]

theorem matched_of_size (hall : ∀ x, x ∈ enum)
    (hs : ∀ i : Fin N, 2*i.val < Fintype.card F) :
    Function.Injective (factor enum h) ∧
      Function.Injective (fun i => h i * factor enum h i) := by
  constructor
  · intro i j he
    rcases lt_trichotomy i j with hi|hi|hi
    · exact ((no_reuse enum h hall hi (hs j)).1 he).elim
    · exact hi
    · exact ((no_reuse enum h hall hi (hs i)).1 he.symm).elim
  · intro i j he
    rcases lt_trichotomy i j with hi|hi|hi
    · exact ((no_reuse enum h hall hi (hs j)).2 he).elim
    · exact hi
    · exact ((no_reuse enum h hall hi (hs i)).2 he.symm).elim

/-- The choice in (64). The input list itself need not be injective. -/
theorem matched (hall : ∀ x, x ∈ enum) (hc : Fintype.card F = 168*N) :
    Function.Injective (factor enum h) ∧
      Function.Injective (fun i => h i * factor enum h i) :=
  matched_of_size enum h hall (fun i => by omega)

theorem matched_transfer (hall : ∀ x, x ∈ enum) (hc : Fintype.card F = 168*N)
    (f : F → ℝ) (hf : ∀ t, 0 ≤ f t) :
    (𝔼 i, (f (factor enum h i) + f (h i * factor enum h i))) ≤
      336 * (𝔼 t, f t) := by
  obtain ⟨hk,hp⟩ := matched enum h hall hc
  exact transfer h (factor enum h) hk hp hc f hf

end Greedy

section Cost
variable [Group F] [DecidableEq F]

/-- Charge one comparison for every element of the forbidden list at each
visited candidate. This covers even a full traversal on membership. -/
def search (bad : List F) : List F → Option F × ℕ
  | [] => (none,0)
  | x :: xs =>
    if x ∈ bad then
      let t := search bad xs
      (t.1, t.2 + bad.length)
    else (some x, bad.length)

omit [Group F] in
theorem search_spec (bad enum : List F) :
    (search bad enum).1 = enum.find? (fun x => decide (x ∉ bad)) ∧
      (search bad enum).2 ≤ enum.length * bad.length := by
  induction enum with
  | nil => simp [search]
  | cons x xs ih =>
    by_cases hx : x ∈ bad
    · simp only [search, if_pos hx,List.length_cons,Nat.succ_mul]
      exact ⟨by simp [hx,ih.1], Nat.add_le_add_right ih.2 _⟩
    · simp [search,hx,List.length_cons,Nat.succ_mul]

/-- A pass through the address list. At step n, charge 2n group operations
for the translated forbidden set and one for the chosen product, in addition
to candidate comparisons. This count treats group elements as atomic and
does not charge for generating the enumeration or addresses. -/
def run (enum : List F) (h : Fin N → F) : ℕ → List (F × F) × ℕ
  | 0 => ([],0)
  | n+1 =>
    let p := run enum h n
    if hi : n < N then
      let a := h ⟨n,hi⟩
      let t := search (forbidden a p.1) enum
      let x := t.1.getD 1
      ((x,a*x) :: p.1, p.2 + (2*n + 1 + t.2))
    else p

variable (enum : List F) (h : Fin N → F)

theorem run_spec (n : ℕ) : (run enum h n).1 = history enum h n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run,history]
    dsimp only
    split
    · simp only [ih, first, (search_spec _ enum).1]
    · exact ih

theorem run_charge {n : ℕ} (hn : n ≤ N) :
    (run enum h n).2 ≤ n * (2*N + 1 + enum.length * (2*N)) := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    let i : Fin N := ⟨n,hn⟩
    have hstep := (search_spec (forbidden (h i) (history enum h n)) enum).2
    rw [forbidden_length enum h i] at hstep
    rw [run]
    dsimp only
    rw [dif_pos (show n < N from hn)]
    dsimp only
    rw [run_spec, Nat.succ_mul n (2*N + 1 + enum.length * (2*N))]
    refine Nat.add_le_add (ih (by omega)) (Nat.add_le_add (show 2*n+1 ≤ 2*N+1 by omega) ?_)
    exact hstep.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 i.isLt.le))

theorem history_index (i : Fin N) {n : ℕ} (hn : n ≤ N) (hi : i.val < n) :
    (history enum h n).reverse[i.val]? =
      some (factor enum h i, h i * factor enum h i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : i.val = n
    · subst n
      rw [history_step enum h i, List.reverse_cons, List.getElem?_append_right]
      · simp only [List.length_reverse, history_length enum h i.isLt.le, Nat.sub_self]
        rfl
      · rw [List.length_reverse, history_length enum h i.isLt.le]
    · rw [history_step enum h (⟨n,hn⟩ : Fin N), List.reverse_cons, List.getElem?_append_left]
      · exact ih (by omega) (by omega)
      · rw [List.length_reverse, history_length enum h (show n ≤ N by omega)]
        omega

/-- A single run constructs every right factor and product in the specified
index order after reversing its output list. -/
theorem run_index (i : Fin N) :
    (run enum h N).1.reverse[i.val]? =
      some (factor enum h i, h i * factor enum h i) := by
  rw [run_spec]
  exact history_index enum h i le_rfl i.isLt

theorem cubic_charge (he : enum.length = 168*N) :
    (run enum h N).2 ≤ 336*N^3 + 2*N^2 + N := by
  apply (run_charge enum h (n := N) le_rfl).trans
  rw [he]
  exact le_of_eq (by ring)

end Cost

section Support
variable [Group F] [DecidableEq F] {Γ L : Type*}

/-- The two kinds of multiplication tests, (63) and (64), with all
generator and list identifiers retained. -/
def test (enum : List F) (gen : Γ → F) (lists : L → Fin N → F) :
    (Γ × F) ⊕ (L × Fin N) → F × F
  | .inl (s,t) => (gen s,t)
  | .inr (a,i) => (lists a i, factor enum (lists a) i)

open scoped Classical in
/-- Any deterministic compilation of a pair into a word has support bounded
by the number of tests. The coefficient depends only on the two fixed
index types. -/
theorem support [Fintype F] [Fintype Γ] [Fintype L]
    (enum : List F) (gen : Γ → F) (lists : L → Fin N → F)
    (hc : Fintype.card F = 168*N) {W : Type*} (word : F × F → W) :
    Fintype.card (Set.range (word ∘ test enum gen lists)) ≤
      (168 * Fintype.card Γ + Fintype.card L) * N := by
  apply (Fintype.card_range_le _).trans
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,hc]
  exact le_of_eq (by ring)

end Support

section Enumerated
variable [Group F] [DecidableEq F] [Fintype F]

/-- One enumeration of the group works for every list and every nonnegative
cost function. The algorithm has no dependence on either a representation
or any numerical approximation used to analyse the tests. -/
theorem algorithm (e : Fin (Fintype.card F) ≃ F) (h : Fin N → F)
    (hc : Fintype.card F = 168*N) :
    let enum := List.ofFn e
    let k := factor enum h
    Function.Injective k ∧ Function.Injective (fun i => h i * k i) ∧
    (∀ i, (run enum h N).1.reverse[i.val]? = some (k i, h i * k i)) ∧
    (run enum h N).2 ≤ 336*N^3 + 2*N^2 + N ∧
    (∀ f : F → ℝ, (∀ t, 0 ≤ f t) →
      (𝔼 i, (f (k i) + f (h i * k i))) ≤ 336 * (𝔼 t, f t)) := by
  have hall : ∀ x, x ∈ List.ofFn e := fun x => List.mem_ofFn.mpr (e.surjective x)
  obtain ⟨hk,hp⟩ := matched _ h hall hc
  exact ⟨hk,hp,run_index _ h,cubic_charge _ h (List.length_ofFn.trans hc),
    matched_transfer _ h hall hc⟩

end Enumerated

end PZK.SparseMatch

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

/-! Base-N reconstruction and the polynomial evaluation bound in §3.1.
The alphabet can inject into a larger field. Equality of their sizes is
needed only to turn field elements back into alphabet symbols. -/

noncomputable section

namespace PZK.Message

open Polynomial Finset

def digit (N Y i : ℕ) : ℕ := Y / N^i % N

theorem sum_digits (N Y k : ℕ) :
    (∑ i ∈ range k, digit N Y i * N^i) + Y/N^k * N^k = Y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, add_assoc, pow_succ, ← Nat.div_div_eq_div_mul]
    change (∑ i ∈ range k, digit N Y i * N^i) +
      (Y / N^k % N * N^k + Y / N^k / N * (N^k * N)) = Y
    rw [show Y / N^k % N * N^k + Y / N^k / N * (N^k * N) =
      (Y / N^k % N + N * (Y / N^k / N)) * N^k by ring, Nat.mod_add_div]
    exact ih

theorem expand_digits {N Y k : ℕ} (hY : Y < N^k) :
    (∑ i ∈ range k, digit N Y i * N^i) = Y := by
  simpa [Nat.div_eq_of_lt hY] using sum_digits N Y k

theorem digits_ext {N Y E k : ℕ} (hY : Y < N^k) (hE : E < N^k)
    (heq : ∀ i < k, digit N Y i = digit N E i) : Y = E := by
  exact (expand_digits hY).symm.trans ((sum_congr rfl fun i hi =>
    congrArg (· * N^i) (heq i (mem_range.mp hi))).trans (expand_digits hE))

def radix (N : ℕ) [NeZero N] (Y i : ℕ) : Fin N :=
  ⟨digit N Y i, Nat.mod_lt _ (NeZero.pos _)⟩

section

variable {K : Type*} [Field K] {N : ℕ} [NeZero N]

def poly (f : Fin N → K) (k Y : ℕ) : K[X] :=
  ∑ i ∈ range k, monomial i (f (radix N Y i))

theorem poly_coeff (f : Fin N → K) (k Y i : ℕ) :
    (poly f k Y).coeff i = if i < k then f (radix N Y i) else 0 := by
  simp [poly, finset_sum_coeff, coeff_monomial]

theorem poly_eval (f : Fin N → K) (k Y : ℕ) (j : Fin N) :
    eval (f j) (poly f k Y) = ∑ i ∈ range k, f (radix N Y i) * f j ^ i := by
  simp [poly, eval_finset_sum, eval_monomial]

theorem poly_inj {f : Fin N → K} (hf : Function.Injective f)
    {k Y E : ℕ} (hY : Y < N^k) (hE : E < N^k)
    (heq : poly f k Y = poly f k E) : Y = E := by
  apply digits_ext hY hE
  intro i hi
  have a := congrArg (fun p : K[X] => p.coeff i) heq
  simp only [poly_coeff, if_pos hi] at a
  exact congrArg Fin.val (hf a)

theorem poly_degree (f : Fin N → K) (k Y : ℕ) (hk : 0 < k) :
    (poly f k Y).natDegree < k := by
  apply Nat.lt_of_le_pred hk
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [Nat.pred_eq_sub_one] at hi
  rw [poly_coeff, if_neg (show ¬i < k by omega)]

theorem evaluation_bound {f : Fin N → K} (hf : Function.Injective f)
    {k Y E : ℕ} (hY : Y < N^k) (hE : E < N^k) (hne : Y ≠ E)
    (s : Finset (Fin N))
    (hs : ∀ j ∈ s, eval (f j) (poly f k Y) = eval (f j) (poly f k E)) :
    s.card < k := by
  classical
  have hk : 0 < k := by
    by_contra! h
    have hk0 : k = 0 := by omega
    rw [hk0, pow_zero] at hY hE
    omega
  let p := poly f k Y - poly f k E
  have hp : p ≠ 0 := sub_ne_zero.mpr fun eq => hne (poly_inj hf hY hE eq)
  have hd : p.natDegree < k := lt_of_le_of_lt (natDegree_sub_le _ _)
    (max_lt (poly_degree f k Y hk) (poly_degree f k E hk))
  have hs' : s.image f ⊆ p.roots.toFinset := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    rw [Multiset.mem_toFinset, mem_roots hp, IsRoot.def]
    exact (eval_sub _ _ _).trans (sub_eq_zero.mpr (hs j hj))
  calc
    s.card = (s.image f).card := (card_image_of_injective _ hf).symm
    _ ≤ p.roots.toFinset.card := card_le_card hs'
    _ ≤ p.roots.card := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := card_roots' p
    _ < k := hd

/-- Equation (23), for any presentation of the finite field. -/
def word (e : Fin N ≃ K) (k Y : ℕ) (j : Fin N) : Fin N :=
  e.symm (eval (e j) (poly e k Y))

theorem word_eq (e : Fin N ≃ K) (k Y : ℕ) (j : Fin N) :
    word e k Y j = e.symm (∑ i ∈ range k, e (radix N Y i) * e j ^ i) := by
  rw [word, poly_eval]

theorem agreement_lt (e : Fin N ≃ K) {k Y E : ℕ} (_hk : 0 < k)
    (hY : Y < N^k) (hE : E < N^k) (hne : Y ≠ E) :
    (univ.filter (fun j : Fin N => word e k Y j = word e k E j)).card < k := by
  apply evaluation_bound e.injective hY hE hne
  intro j hj
  exact e.symm.injective (mem_filter.mp hj).2

end

end PZK.Message

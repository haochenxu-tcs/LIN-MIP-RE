import LinearTest.Distance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Group

/-!
The native word layer of Proposition 3.1. This file works with individual
relations prior to the substitution of their physical parity gadgets.
The metric estimates allow arbitrary private intermediate values.
-/
namespace LinearTest.Words

variable {I G : Type*} [Group G]

/-- The product in the order written, with the empty word allowed. -/
def word (Y : I → G) : List I → G
  | [] => 1
  | i :: w => Y i * word Y w

def conj (g x : G) : G := g * x * g⁻¹

theorem conj_mul (g x y : G) : conj g (x * y) = conj g x * conj g y := by
  unfold conj
  group

theorem conj_comp (g h x : G) : conj (g * h) x = conj g (conj h x) := by
  unfold conj
  group

theorem conj_one (g : G) : conj g 1 = 1 := by simp [conj]

theorem conj_sq (g x : G) (hx : x * x = 1) :
    conj g x * conj g x = 1 := by rw [← conj_mul, hx, conj_one]

/-- Private variables are indexed by suffix length. The chain starts at
the right hand end of the word. -/
def Chain (Z : I → G) (v : ℕ → G) : List I → Prop
  | [] => True
  | i :: w => v (w.length + 1) = conj (Z i) (v w.length) ∧ Chain Z v w

theorem chain_eq (Z : I → G) (v : ℕ → G) (w : List I) (h : Chain Z v w) :
    v w.length = conj (word Z w) (v 0) := by
  induction w with
  | nil => simp [word, conj]
  | cons i w ih =>
    rw [List.length_cons, h.1, ih h.2, word, conj_comp]

/-- When the word in the Z-copy vanishes, the successive conjugates
give an exact chain of involutions with both endpoints identified. -/
theorem make_chain (Z : I → G) (w : List I) (C : G)
    (hC : C * C = 1) (hw : word Z w = 1) :
    ∃ v : ℕ → G, v 0 = C ∧ v w.length = C ∧ Chain Z v w ∧ ∀ n, v n * v n = 1 := by
  have aux (l : List I) :
      ∃ v : ℕ → G, v 0 = C ∧ Chain Z v l ∧ ∀ n, v n * v n = 1 := by
    induction l with
    | nil => exact ⟨fun _ => C, rfl, trivial, fun _ => hC⟩
    | cons i l ih =>
      obtain ⟨u, hu, hl, hi⟩ := ih
      let v := fun n => if n = l.length + 1 then conj (Z i) (u l.length) else u n
      have agree (n : ℕ) (hn : n ≤ l.length) : v n = u n := by
        simp [v, show n ≠ l.length + 1 by omega]
      have keep (l' : List I) (h' : Chain Z u l') (le : l'.length ≤ l.length) :
          Chain Z v l' := by
        induction l' with
        | nil => trivial
        | cons j r hr =>
          rw [List.length_cons] at le
          exact ⟨by rw [agree _ le, agree _ (by omega), h'.1], hr h'.2 (by omega)⟩
      refine ⟨v, (agree _ (Nat.zero_le _)).trans hu,
        ⟨by rw [agree _ le_rfl]; simp [v], keep l hl le_rfl⟩, ?_⟩
      intro n
      dsimp [v]
      split
      · exact conj_sq _ _ (hi _)
      · exact hi _
  obtain ⟨v, hv, h, hi⟩ := aux w
  refine ⟨v, hv, ?_, h, hi⟩
  rw [chain_eq Z v w h, hv, hw]
  simp [conj]

section Errors

variable (d : G → G → ℝ) (Y Z X : I → G)

/-- Commute a single Z-letter through the Y-letters to its right. -/
def swapCost (z : G) : List I → ℝ
  | [] => 0
  | i :: w => d (Y i * z) (z * Y i) + swapCost z w

/-- Distances for the cross commutations and the two native ports. -/
def portCost (H : G) : List I → ℝ
  | [] => 0
  | i :: w => swapCost d Y (Z i) w + d (Y i * Z i) (X i) +
      d (X i) (conj H (Z i)) + portCost H w

/-- The cost of each step of an endpoint chain. -/
def chainCost (v : ℕ → G) : List I → ℝ
  | [] => 0
  | i :: w => d (conj (Z i) (v w.length)) (v (w.length + 1)) + chainCost v w

variable {d} (hd : BiInvariant d)
include hd

theorem under_conj (g x y : G) : d (conj g x) (conj g y) = d x y := by
  unfold conj
  rw [hd.right, hd.left]

theorem swap_bound (z : G) (w : List I) :
    d (word Y w * z) (z * word Y w) ≤ swapCost d Y z w := by
  induction w with
  | nil => simp [word, swapCost, hd.self]
  | cons i w ih =>
    rw [word, swapCost, mul_assoc, ← mul_assoc z]
    refine (hd.triangle _ (Y i * (z * word Y w)) _).trans ?_
    rw [hd.left, ← mul_assoc, hd.right]
    linarith only [ih]

theorem port_bound (H : G) (w : List I) :
    d (word Y w * word Z w) (conj H (word Z w)) ≤ portCost d Y Z X H w := by
  induction w with
  | nil => simp [word, portCost, conj_one, hd.self]
  | cons i w ih =>
    rw [word, word, conj_mul, portCost]
    have move : d (Y i * word Y w * (Z i * word Z w))
        (Y i * Z i * (word Y w * word Z w)) ≤ swapCost d Y (Z i) w := by
      rw [mul_assoc, mul_assoc, hd.left, ← mul_assoc, ← mul_assoc, hd.right]
      exact swap_bound Y hd _ _
    have hp := hd.triangle (Y i * Z i) (X i) (conj H (Z i))
    refine (hd.triangle _ (Y i * Z i * (word Y w * word Z w)) _).trans ?_
    have hm := hd.mul (Y i * Z i) (word Y w * word Z w) (conj H (Z i)) (conj H (word Z w))
    linarith only [move, hp, hm, ih]

theorem chain_bound (v : ℕ → G) (w : List I) :
    d (conj (word Z w) (v 0)) (v w.length) ≤ chainCost d Z v w := by
  induction w with
  | nil => simp [word, chainCost, conj, hd.self]
  | cons i w ih =>
    rw [word, chainCost, List.length_cons, conj_comp]
    refine (hd.triangle _ (conj (Z i) (v w.length)) _).trans ?_
    rw [under_conj hd]
    linarith only [ih]

theorem endpoint_bound (C : G) (v : ℕ → G) (w : List I)
    (hs : v 0 = C) (ht : v w.length = C) :
    d (C * word Z w) (word Z w * C) ≤ chainCost d Z v w := by
  have h := chain_bound Z hd v w
  rw [ht, hs, conj, ← hd.right (word Z w), mul_assoc, inv_mul_cancel, mul_one, hd.symm] at h
  exact h

/-- A dimension-independent, pointwise unsquared residual bound. No
condition on distinctness or non-emptiness of the sampled word. -/
theorem native_word_bound (P Q : G) (u v : ℕ → G) (w : List I)
    (hu : u 0 = P) (hu' : u w.length = P) (hv : v 0 = Q) (hv' : v w.length = Q) :
    d (word Y w) 1 ≤ portCost d Y Z X (P * Q) w + chainCost d Z u w + chainCost d Z v w := by
  have ep := endpoint_bound Z hd P u w hu hu'
  have eq := endpoint_bound Z hd Q v w hv hv'
  let z := word Z w
  have he : d (conj (P * Q) z) z ≤ chainCost d Z u w + chainCost d Z v w := by
    rw [conj, ← hd.right (P * Q), mul_assoc, inv_mul_cancel, mul_one,
      mul_assoc, ← mul_assoc z]
    refine (hd.triangle _ (P * (z * Q)) _).trans ?_
    rw [hd.left, ← mul_assoc, hd.right, add_comm]
    exact add_le_add ep eq
  rw [← hd.right z (word Y w) 1, one_mul, add_assoc]
  exact (hd.triangle _ (conj (P * Q) z) _).trans
    (add_le_add (port_bound Y Z X hd _ _) he)

end Errors
end LinearTest.Words

import LinearTest.TestLimit

/-!
# Replacing letters in bounded compiled tests (P G.3)

The substitution cost counts each occurrence, including repetitions in
expanded masks and all inverse occurrences. No independence between the
letters of a word is required.
-/
noncomputable section
namespace LinearTest.Test
open Atom Words Finset Filter Parity
open scoped BigOperators Topology

section Finite

variable {I A : Type} [Fintype A] [DecidableEq A] {r : A → ℕ}
  {t n L : ℕ} (Y Z : I → U r)

def cost (w : W I) : ℝ :=
  (w.map fun z => HS.dist₂ (Y z.1) (Z z.1) ^ 2).sum

theorem cost_nonneg (w : W I) : 0 ≤ cost Y Z w := by
  apply List.sum_nonneg
  intro a ha
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp ha
  exact sq_nonneg _

theorem cost_word (w : W I) :
    HS.dist₂ (word (orient Y) w) (word (orient Z) w) ^ 2 ≤ w.length * cost Y Z w := by
  let D (z : I × Bool) := HS.dist₂ (Y z.1) (Z z.1)
  have hw : HS.dist₂ (word (orient Y) w) (word (orient Z) w) ≤ (w.map D).sum := by
    induction w with
    | nil => simp [word,HS.invariant.self]
    | cons z w ih =>
      rw [word,word,List.map_cons,List.sum_cons]
      refine (HS.invariant.mul _ _ _ _).trans (add_le_add ?_ ih)
      rcases z with ⟨a,_|_⟩ <;> simp [orient,D,HS.invariant.inv]
  exact (pow_le_pow_left₀ (HS.invariant.nonneg _ _) hw 2).trans (HS.list_sq D w)

variable (p : ℕ) [Fact p.Prime]

def replacement (y : I) (v : Bits t → Test I) : ℝ :=
  𝔼 z, cost Y Z (compile p y (v z))

theorem replacement_nonneg (y : I) (v : Bits t → Test I) :
    0 ≤ replacement Y Z p y v :=
  expect_nonneg fun _ _ => cost_nonneg Y Z _

theorem replace_bound (y : I) (v : Bits t → Test I) (hn : ∀ z, Bounded n L (v z)) :
    average Z p y v ≤ 2 * (average Y p y v + bound p n L * replacement Y Z p y v) := by
  have hp (w : W I) (hw : w.length ≤ bound p n L) :
      HS.dist₂ (word (orient Z) w) 1 ^ 2 ≤
        2 * (HS.dist₂ (word (orient Y) w) 1 ^ 2 + bound p n L * cost Y Z w) := by
    have hc := (cost_word Y Z w).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hw) (cost_nonneg Y Z w))
    have hd := HS.invariant.triangle (word (orient Z) w) (word (orient Y) w) 1
    rw [HS.invariant.symm (word (orient Z) w) (word (orient Y) w)] at hd
    exact (pow_le_pow_left₀ (HS.invariant.nonneg _ _) hd 2).trans (by
      linarith only [hc, sq_nonneg (HS.dist₂ (word (orient Y) w) (word (orient Z) w) -
        HS.dist₂ (word (orient Y) w) 1)])
  have ht := expect_le_expect (s := univ) (fun z _ => hp _ (compile_length p y (v z) (hn z)))
  rwa [← mul_expect, expect_add_distrib, ← mul_expect] at ht

end Finite

variable {I A : ℕ → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  {r : ∀ i, A i → ℕ} {t : ℕ → ℕ}

theorem replace_limit (p : ℕ) [Fact p.Prime] {Y Z : ∀ i, I i → U (r i)} {y : ∀ i, I i}
    {v : ∀ i, Bits (t i) → Test (I i)} {l : Filter ℕ} {n L : ℕ}
    (hn : ∀ i z, Bounded n L (v i z))
    (ha : Tendsto (fun i => average (Y i) p (y i) (v i)) l (𝓝 0))
    (hc : Tendsto (fun i => replacement (Y i) (Z i) p (y i) (v i)) l (𝓝 0)) :
    Tendsto (fun i => average (Z i) p (y i) (v i)) l (𝓝 0) := by
  refine squeeze_zero (fun i => expect_nonneg fun z _ => sq_nonneg _)
    (fun i => replace_bound (Y i) (Z i) p (y i) (v i) (hn i)) ?_
  simpa only [mul_zero,add_zero] using
    (ha.add (hc.const_mul (bound p n L : ℝ))).const_mul 2

end LinearTest.Test

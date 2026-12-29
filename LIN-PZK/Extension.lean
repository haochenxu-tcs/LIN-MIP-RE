import RowData
import Mathlib.Algebra.Star.Basic
import Mathlib.Algebra.Group.Commute.Defs

/-!
# The operator construction in Lemma 10.3

The proof works in a possibly noncommutative star monoid. In a complex
matrix algebra, `IsReflection` expresses self-adjointness and square one.
Products below use the order of the original row. Only variables in a
common row are required to commute.
-/

noncomputable section
namespace PZK.Extension
open PZK.Labels

variable {M : Type*} [Monoid M] {R V : Type} {G : Rows R V}

/-- Multiply the first `n` entries from left to right, starting at index zero. -/
def initialProduct (f : ℕ → M) : ℕ → M
  | 0 => 1
  | i+1 => initialProduct f i * f i

def padded {n : ℕ} (f : Fin n → M) (i : ℕ) : M :=
  if h : i < n then f ⟨i,h⟩ else 1

def rowProduct {n : ℕ} (f : Fin n → M) := initialProduct (padded f) n

theorem beyond_row {n : ℕ} (f : Fin n → M) (m : ℕ) (h : n ≤ m) :
    initialProduct (padded f) m = rowProduct f := by
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [initialProduct, ih, padded, dif_neg (Nat.not_lt.mpr hm), mul_one]

variable [StarMul M]

structure IsReflection (a : M) : Prop where
  herm : star a = a
  sq : a * a = 1

theorem one_reflection : IsReflection (1 : M) := ⟨star_one M, one_mul _⟩

theorem IsReflection.mul {a b : M} (ha : IsReflection a) (hb : IsReflection b)
    (h : Commute a b) : IsReflection (a * b) := by
  constructor
  · rw [star_mul, ha.herm, hb.herm, h.eq]
  · rw [h.symm.mul_mul_mul_comm, ha.sq, hb.sq, one_mul]

omit [StarMul M] in
private theorem initial_comm (f : ℕ → M) (h : ∀ i j, Commute (f i) (f j))
    (i j : ℕ) : Commute (initialProduct f i) (f j) := by
  induction i with
  | zero => exact Commute.one_left _
  | succ i ih => exact ih.mul_left (h i j)

private theorem initial_refl (f : ℕ → M) (h : ∀ i j, Commute (f i) (f j))
    (hf : ∀ i, IsReflection (f i)) (i : ℕ) : IsReflection (initialProduct f i) := by
  induction i with
  | zero => exact one_reflection
  | succ i ih => exact ih.mul (hf i) (initial_comm f h i i)

/-- A solution on the source rows. The prescribed sign in a matrix
algebra is `1` for a zero right-hand side and `-1` otherwise. -/
structure Source (G : Rows R V) (sign : R → M) (X : V → M) : Prop where
  refl : ∀ v, IsReflection (X v)
  comm : ∀ r i j, Commute (X (G.entry r i)) (X (G.entry r j))
  prod : ∀ r, rowProduct (fun i => X (G.entry r i)) = sign r

/-- The fourth factor of each nonsingleton row is the common padding
variable, whose value is the identity. -/
structure Check (a b c sign : M) : Prop where
  ab : Commute a b
  ac : Commute a c
  bc : Commute b c
  prod : a * b * c = sign

private theorem check_mul {a b : M} (ha : IsReflection a) (hb : IsReflection b)
    (h : Commute a b) : Check a b (a * b) 1 :=
  ⟨h, (Commute.refl a).mul_right h, h.symm.mul_right (Commute.refl b),
    (ha.mul hb h).sq⟩

/-- Share zero (share one in the paper) carries the original observable. -/
def shareOp (X : V → M) (s : Share V) : M := if s.2.val = 0 then X s.1 else 1

open scoped Classical in
/-- Equal to the ordinary product for co-occurring shares. Unused pairs
in the ambient name space receive the identity when there is no commutation. -/
def unorderedProduct (a b : M) : M := if Commute a b then a * b else 1

omit [StarMul M] in
theorem unordered_swap (a b : M) : unorderedProduct a b = unorderedProduct b a := by
  by_cases h : Commute a b
  · exact (if_pos h).trans (h.eq.trans (if_pos h.symm).symm)
  · rw [unorderedProduct, unorderedProduct, if_neg h, if_neg (fun hc => h hc.symm)]

def pairOp (X : V → M) (p : Pair V) : M :=
  Quotient.lift (fun d : Distinct V =>
    unorderedProduct (shareOp X d.fst) (shareOp X d.snd)) (by
      intro d e h
      dsimp only
      rcases h with ⟨hf,hs⟩ | ⟨hf,hs⟩
      · rw [hf,hs]
      · rw [hf,hs,unordered_swap]) p

def blockOp (G : Rows R V) (X : V → M) (r : R) : ℕ → M :=
  padded (fun i => X (G.entry r i))

/-- A single assignment on all variable names of the transformed game. -/
def extend (G : Rows R V) (X : V → M) : Var G → M
  | .zero => 1
  | .single s => shareOp X s
  | .pair p => pairOp X p
  | .cycle r i => initialProduct (blockOp G X r) i.val

omit [StarMul M] in
theorem share_at (X : V → M) (r : R) (i : Index G r) :
    shareOp X (atIndex G r i) = blockOp G X r i.val := by
  have hk := G.pos r
  unfold blockOp shareOp padded
  by_cases hi : i.val < G.k r
  · simp [atIndex, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi, hi]
  · have hdiv : i.val / G.k r ≠ 0 :=
      Nat.ne_of_gt (Nat.div_pos (Nat.le_of_not_gt hi) hk)
    simp [atIndex, hi, hdiv]

/-- Equations (200), (201), and the singleton, with pairwise commutation. -/
structure Target (G : Rows R V) (sign : R → M) (Y : Var G → M) : Prop where
  refl : ∀ u, IsReflection (Y u)
  pin : Y .zero = 1
  cycle : ∀ r (i : Index G r),
    Check (Y (.cycle r i)) (Y (.single (atIndex G r i)))
      (Y (.cycle r (nextIndex G r i))) (if i.val+1 = 5*G.k r then sign r else 1)
  pair : ∀ r (i j : Index G r) (h : i ≠ j),
    Check (Y (.single (atIndex G r i))) (Y (.single (atIndex G r j)))
      (Y (pairVar (atIndex G r i) (atIndex G r j) (fun e => h (atIndex_inj G r e)))) 1

variable {sign : R → M} {X : V → M}

private theorem Source.share_refl (h : Source G sign X) (s : Share V) :
    IsReflection (shareOp X s) := by
  unfold shareOp
  split
  · exact h.refl _
  · exact one_reflection

private theorem Source.block_refl (h : Source G sign X) (r : R) (i : ℕ) :
    IsReflection (blockOp G X r i) := by
  unfold blockOp padded
  split
  · exact h.refl _
  · exact one_reflection

private theorem Source.block_comm (h : Source G sign X) (r : R) (i j : ℕ) :
    Commute (blockOp G X r i) (blockOp G X r j) := by
  unfold blockOp padded
  split <;> split
  · exact h.comm r _ _
  · exact Commute.one_right _
  · exact Commute.one_left _
  · exact Commute.one_left _

private theorem Source.all_refl (h : Source G sign X) (u : Var G) :
    IsReflection (extend G X u) := by
  cases u with
  | zero => exact one_reflection
  | single s => exact h.share_refl s
  | cycle r i => exact initial_refl _ (h.block_comm r) (h.block_refl r) i.val
  | pair p =>
    refine Quotient.inductionOn p ?_
    intro d
    change IsReflection (unorderedProduct (shareOp X d.fst) (shareOp X d.snd))
    unfold unorderedProduct
    split
    · exact (h.share_refl _).mul (h.share_refl _) (by assumption)
    · exact one_reflection

theorem extend_exact (h : Source G sign X) : Target G sign (extend G X) := by
  refine ⟨h.all_refl, rfl, ?_, ?_⟩
  · intro r i
    simp only [extend, share_at]
    have hf := h.block_refl r
    have hc := h.block_comm r
    have hcomm := initial_comm _ hc i.val i.val
    by_cases hn : i.val + 1 < 5 * G.k r
    · rw [nextIndex, dif_pos hn, if_neg hn.ne]
      exact check_mul (initial_refl _ hc hf i.val) (hf i.val) hcomm
    · have he : i.val+1 = 5*G.k r := by have := i.isLt; omega
      rw [nextIndex, dif_neg hn, if_pos he]
      refine ⟨hcomm, Commute.one_right _, Commute.one_right _, ?_⟩
      change initialProduct (blockOp G X r) (i.val+1) * 1 = sign r
      rw [mul_one, he, blockOp, beyond_row _ _ (by omega), h.prod]
  · intro r i j hij
    change Check (shareOp X (atIndex G r i)) (shareOp X (atIndex G r j))
      (unorderedProduct (shareOp X (atIndex G r i)) (shareOp X (atIndex G r j))) 1
    rw [share_at, share_at, unorderedProduct, if_pos (h.block_comm r i.val j.val)]
    exact check_mul (h.block_refl r i.val) (h.block_refl r j.val) (h.block_comm r _ _)

end PZK.Extension

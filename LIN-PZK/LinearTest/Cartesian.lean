import LinearTest.AtomFamily
import LinearTest.TestField
import Mathlib.Algebra.Order.BigOperators.Expect

/-! # Diagonal Cartesian powers and preservation of point tests (P §5) -/
noncomputable section
namespace LinearTest.Sofic
open Finset Equiv
open scoped Classical BigOperators
variable {X I : Type} {k : ℕ}

/-- The representation is diagonal on the Cartesian product, not on a sum. -/
def diagonal (X : Type) (k : ℕ) : Perm X →* Perm (Fin k → X) where
  toFun g := Equiv.arrowCongr (Equiv.refl (Fin k)) g
  map_one' := rfl
  map_mul' _ _ := rfl

theorem diagonal_apply (g : Perm X) (x : Fin k → X) (i : Fin k) :
    diagonal X k g x i = g (x i) := rfl

theorem first_expect [Fintype X] [Nonempty X] (j : Fin k) (f : X → ℝ) :
    (𝔼 x : Fin k → X, f (x j)) = 𝔼 a, f a := by
  let e := Equiv.piSplitAt j (fun _ => X)
  rw [Fintype.expect_equiv e (fun x => f (x j)) (fun x => f x.1) (fun _ => rfl),
    ← univ_product_univ, expect_product]
  simp only [Fintype.expect_const]

def agree [Fintype X] (σ τ : Perm X) :=
  (Nat.card {x : X // σ x = τ x} : ℝ) / Fintype.card X

theorem agree_pow [Fintype X] (σ τ : Perm X) (k : ℕ) :
    agree (diagonal X k σ) (diagonal X k τ) = agree σ τ ^ k := by
  let e : {x : Fin k → X // diagonal X k σ x = diagonal X k τ x} ≃
      (Fin k → {x : X // σ x = τ x}) := {
    toFun := fun x i => ⟨x.1 i, congrFun x.2 i⟩
    invFun := fun z => ⟨fun i => (z i).1,funext fun i => (z i).2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  unfold agree
  rw [Nat.card_congr e]
  simp only [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,div_pow]

def raise (k : ℕ) (S : I → Perm X) := fun i => diagonal X k (S i)

theorem word_apply (S : I → Perm X) (w : Test.W I) (x : Fin k → X) (j : Fin k) :
    Words.word (Atom.orient (raise k S)) w x j = Words.word (Atom.orient S) w (x j) := by
  unfold raise
  rw [← Test.word_map]
  rfl

variable {p : ℕ} [Fact p.Prime]
theorem mask_apply (S : I → Perm X) (l : List (Test.Port I)) (j : Fin k) (f : X → ZMod p)
    (x : Fin k → X) :
    Character.observed (fun z => f (z j)) (Test.queries (raise k S) l) x =
      Character.observed f (Test.queries S l) (x j) := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    have hp : (Words.word (Atom.orient (raise k S)) a.1)⁻¹ x j =
        (Words.word (Atom.orient S) a.1)⁻¹ (x j) := by
      unfold raise
      rw [← Test.word_map,← map_inv]
      rfl
    unfold Test.queries at ih ⊢
    simp only [List.map_cons,Character.observed,ih,hp]

theorem second_apply (S : I → Perm X) (a b : Test.W I) (j : Fin k) (f : X → ZMod p)
    (x : Fin k → X) :
    Affine.delta (MonoidHom.id _) (Words.word (Atom.orient (raise k S)) a)
      (Affine.delta (MonoidHom.id _) (Words.word (Atom.orient (raise k S)) b)
        (fun z => f (z j))) x =
    Affine.delta (MonoidHom.id _) (Words.word (Atom.orient S) a)
      (Affine.delta (MonoidHom.id _) (Words.word (Atom.orient S) b) f) (x j) := by
  unfold raise
  simp only [Affine.delta_delta,MonoidHom.id_apply,← Test.word_map,← map_inv,← map_mul]
  rfl

omit [Fact p.Prime] in
theorem field_mean [Fintype X] [Nonempty X] (j : Fin k) (f : X → ZMod p) :
    Atom.failure (fun x : Fin k → X => f (x j)) = Atom.failure f := by
  have h := first_expect j (fun a => if f a ≠ 0 then (1:ℝ) else 0)
  simpa only [Atom.failure, card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
    Fintype.expect_eq_sum_div_card] using h

end LinearTest.Sofic

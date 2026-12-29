import Mathlib.NumberTheory.Dioph
import Mathlib.Computability.Partrec

/-!
# Substitution and partial-recursive graphs

Work uniformly in every finite context of natural number variables.
Existential witnesses supply the values of intermediate partial calls.
No totality hypothesis on these calls is needed.
-/

namespace LinearTest.DPRM
open Dioph

variable {α : Type} {x y : (α → ℕ) → ℕ}

private theorem pair_formula (a b c : ℕ) :
    (a < b ∧ b * b + a = c ∨ b ≤ a ∧ a * a + a + b = c) ↔ Nat.pair a b = c := by
  by_cases h : a < b
  · simp [Nat.pair, h, Nat.not_le.mpr h]
  · simp [Nat.pair, h, Nat.le_of_not_gt h]

theorem pair_dioph (hx : DiophFn x) (hy : DiophFn y) :
    DiophFn (fun v => Nat.pair (x v) (y v)) := by
  have a := reindex_diophFn some hx
  have b := reindex_diophFn some hy
  have c := proj_dioph (none : Option α)
  exact Dioph.ext (Dioph.union
    (Dioph.inter (lt_dioph a b) (eq_dioph (add_dioph (mul_dioph b b) a) c))
    (Dioph.inter (le_dioph b a) (eq_dioph (add_dioph (add_dioph (mul_dioph a a) a) b) c)))
    (fun _ => pair_formula _ _ _)

/-- Existential closure expressed using the extra variable at none. -/
theorem exists_dioph {P : (α → ℕ) → ℕ → Prop}
    (hp : Dioph (fun v : Option α → ℕ => P (v ∘ some) (v none))) :
    Dioph (fun v => ∃ z, P v z) :=
  ex1_dioph hp

theorem left_dioph (hx : DiophFn x) :
    DiophFn (fun v => (x v).unpair.1) := by
  have h : Dioph (fun v : Option α → ℕ => ∃ z, Nat.pair (v none) z = x (v ∘ some)) := by
    apply exists_dioph
    exact eq_dioph (pair_dioph (proj_dioph (some none)) (proj_dioph none))
      (reindex_diophFn some (reindex_diophFn some hx))
  refine Dioph.ext h fun v => ?_
  change (∃ z, Nat.pair (v none) z = x (v ∘ some)) ↔ (x (v ∘ some)).unpair.1 = v none
  constructor
  · rintro ⟨z, hz⟩
    rw [← hz, Nat.unpair_pair]
  · intro he
    exact ⟨(x (v ∘ some)).unpair.2, by rw [← he, Nat.pair_unpair]⟩

theorem right_dioph (hx : DiophFn x) :
    DiophFn (fun v => (x v).unpair.2) := by
  have h : Dioph (fun v : Option α → ℕ => ∃ z, Nat.pair z (v none) = x (v ∘ some)) := by
    apply exists_dioph
    exact eq_dioph (pair_dioph (proj_dioph none) (proj_dioph (some none)))
      (reindex_diophFn some (reindex_diophFn some hx))
  refine Dioph.ext h fun v => ?_
  change (∃ z, Nat.pair z (v none) = x (v ∘ some)) ↔ (x (v ∘ some)).unpair.2 = v none
  constructor
  · rintro ⟨z, hz⟩
    rw [← hz, Nat.unpair_pair]
  · intro he
    exact ⟨(x (v ∘ some)).unpair.1, by rw [← he, Nat.pair_unpair]⟩

def Graph (f : ℕ →. ℕ) : Prop :=
  ∀ {β : Type} [Fintype β] {a b : (β → ℕ) → ℕ}, DiophFn a → DiophFn b →
    Dioph (fun v => b v ∈ f (a v))

variable {f g : ℕ →. ℕ}

private theorem pair_mem (F G : Part ℕ) (n : ℕ) :
    n ∈ (Nat.pair <$> F <*> G) ↔ ∃ a b, a ∈ F ∧ b ∈ G ∧ Nat.pair a b = n := by
  simp [Seq.seq, Part.mem_bind_iff, Part.mem_map_iff]

theorem Graph.pair (hf : Graph f) (hg : Graph g) :
    Graph (fun n => Nat.pair <$> f n <*> g n) := by
  intro β _ a b ha hb
  have h : Dioph (fun v => ∃ u w, u ∈ f (a v) ∧ w ∈ g (a v) ∧ Nat.pair u w = b v) := by
    apply exists_dioph
    apply exists_dioph
    have hx := reindex_diophFn some (reindex_diophFn some ha)
    have hy := reindex_diophFn some (reindex_diophFn some hb)
    have hu := proj_dioph (some none : Option (Option β))
    have hw := proj_dioph (none : Option (Option β))
    exact Dioph.inter (hf hx hu) (Dioph.inter (hg hx hw) (eq_dioph (pair_dioph hu hw) hy))
  exact Dioph.ext h fun _ => (pair_mem _ _ _).symm

theorem Graph.comp (hf : Graph f) (hg : Graph g) :
    Graph (fun n => g n >>= f) := by
  intro β _ a b ha hb
  have h : Dioph (fun v => ∃ u, u ∈ g (a v) ∧ b v ∈ f u) := by
    apply exists_dioph
    exact Dioph.inter (hg (reindex_diophFn some ha) (proj_dioph none))
      (hf (proj_dioph none) (reindex_diophFn some hb))
  exact Dioph.ext h fun _ => Part.mem_bind_iff.symm

end LinearTest.DPRM

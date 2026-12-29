import Mathlib.NumberTheory.Dioph
import LinearTest.RegisterEndpoint

/-!
# Mathlib Diophantine sets and fixed gate systems

Mathlib's definition of Dioph permits the witness index type to be infinite.
Each specific polynomial only uses finitely many of those coordinates. We prove
this support property, reindex the used coordinates by a single finite type, and
translate every integer polynomial to the syntax of P A.1 / E 2.1.

This is a characterization of Diophantine sets. It does not assert that all
recursively enumerable sets are Diophantine.
-/
namespace LinearTest.PolyGate

private lemma finite_use {α β : Type} {f : (α ⊕ β → ℕ) → ℤ}
    (hf : IsPoly f) :
    ∃ s : Finset β, ∀ (v : α → ℕ) (t t' : β → ℕ),
      (∀ i ∈ s, t i = t' i) → f (Sum.elim v t) = f (Sum.elim v t') := by
  classical
  induction hf with
  | proj i =>
    cases i with
    | inl a => exact ⟨∅, fun _ _ _ _ => rfl⟩
    | inr b =>
      refine ⟨{b}, fun _ t t' h => ?_⟩
      exact congrArg (Nat.cast : ℕ → ℤ) (h b (Finset.mem_singleton_self _))
  | const n => exact ⟨∅, fun _ _ _ _ => rfl⟩
  | sub _ _ ih jh | mul _ _ ih jh =>
    obtain ⟨s,hs⟩ := ih
    obtain ⟨u,hu⟩ := jh
    refine ⟨s ∪ u, fun v t t' h => ?_⟩
    dsimp only
    rw [hs v t t' (fun i hi => h i (Finset.mem_union_left _ hi)),
      hu v t t' (fun i hi => h i (Finset.mem_union_right _ hi))]

/-- Every integer coefficient can be expressed with the literal constants 0 and 1. -/
private lemma coefficient (k : ℕ) (z : ℤ) :
    ∃ H : Poly k, ∀ E m y, eval H E m y = z := by
  have hn (n : ℕ) : ∃ H : Poly k, ∀ E m y, eval H E m y = (n : ℤ) := by
    induction n with
    | zero => exact ⟨.zero, fun _ _ _ => rfl⟩
    | succ n ih =>
      obtain ⟨H,h⟩ := ih
      exact ⟨.add H .one, fun E m y => by simp [eval, h]⟩
  cases z with
  | ofNat n => exact hn n
  | negSucc n =>
    obtain ⟨H,h⟩ := hn (n+1)
    exact ⟨.neg H, fun E m y => by rw [eval, h]; rfl⟩

/-- Substitution of natural-valued expressions into an integer polynomial. -/
private lemma translate {k : ℕ} {α : Type} {f : (α → ℕ) → ℤ}
    (hf : IsPoly f) (v : ℕ → ℕ → (Fin k → ℕ) → α → ℕ)
    (hv : ∀ i, ∃ H : Poly k, ∀ E m y, eval H E m y = v E m y i) :
    ∃ H : Poly k, ∀ E m y, eval H E m y = f (v E m y) := by
  induction hf with
  | proj i => exact hv i
  | const z => exact coefficient k z
  | sub _ _ ih jh =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := jh
    exact ⟨.add p (.neg q), fun E m y => by simp only [eval, hp, hq, sub_eq_add_neg]⟩
  | mul _ _ ih jh =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := jh
    exact ⟨.mul p q, fun E m y => by rw [eval, hp, hq]⟩

private def pair (E m : ℕ) : Bool → ℕ
  | false => E
  | true => m

/-- Translate an arbitrary Mathlib Diophantine relation to one fixed polynomial
with a fixed finite number of nonnegative witnesses. -/
theorem of_dioph (R : ℕ → ℕ → Prop)
    (h : Dioph {v : Bool → ℕ | R (v false) (v true)}) :
    ∃ k, ∃ H : Poly k, ∀ E m, R E m ↔ ∃ y, eval H E m y = 0 := by
  classical
  obtain ⟨β, p, hp⟩ := h
  obtain ⟨s, hs⟩ := finite_use p.isPoly
  let k := Fintype.card s
  let e : s ≃ Fin k := Fintype.equivFin s
  let extend : (Fin k → ℕ) → β → ℕ := fun y b =>
    if hb : b ∈ s then y (e ⟨b,hb⟩) else 0
  let v := fun E m y => Sum.elim (pair E m) (extend y)
  have hv (i : Bool ⊕ β) : ∃ H : Poly k, ∀ E m y, eval H E m y = v E m y i := by
    cases i with
    | inl b =>
      cases b
      · exact ⟨.code, fun _ _ _ => rfl⟩
      · exact ⟨.endpoint, fun _ _ _ => rfl⟩
    | inr b =>
      by_cases hb : b ∈ s
      · exact ⟨.var (e ⟨b,hb⟩), fun E m y => by simp [eval, v, extend, hb]⟩
      · exact ⟨.zero, fun E m y => by simp [eval, v, extend, hb]⟩
  obtain ⟨H,hH⟩ := translate p.isPoly v hv
  refine ⟨k, H, fun E m => (hp (pair E m)).trans ?_⟩
  constructor
  · rintro ⟨t, ht⟩
    let y : Fin k → ℕ := fun j => t (e.symm j).val
    refine ⟨y, ?_⟩
    rw [hH]
    exact (hs (pair E m) (extend y) t (fun i hi => by simp [extend, hi, y])).trans ht
  · rintro ⟨y, hy⟩
    exact ⟨extend y, (hH E m y).symm.trans hy⟩

private lemma eval_isPoly {k : ℕ} (H : Poly k) :
    IsPoly fun v : Bool ⊕ Fin k → ℕ =>
      eval H (v (.inl false)) (v (.inl true)) (fun i => v (.inr i)) := by
  induction H with
  | code => exact IsPoly.proj (α := Bool ⊕ Fin k) (.inl false)
  | endpoint => exact IsPoly.proj (α := Bool ⊕ Fin k) (.inl true)
  | var i => exact IsPoly.proj (α := Bool ⊕ Fin k) (.inr i)
  | zero => exact IsPoly.const 0
  | one => exact IsPoly.const 1
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => exact ih.mul jh
  | neg _ ih => exact ih.neg

/-- Exact equivalence of the finite polynomial syntax with Mathlib's definition. -/
theorem dioph_iff (R : ℕ → ℕ → Prop) :
    Dioph {v : Bool → ℕ | R (v false) (v true)} ↔
    ∃ k, ∃ H : Poly k, ∀ E m, R E m ↔ ∃ y, eval H E m y = 0 := by
  refine ⟨of_dioph R, ?_⟩
  rintro ⟨k,H,h⟩
  exact ⟨Fin k, ⟨_, eval_isPoly H⟩, fun v => h (v false) (v true)⟩

/-- For a unary set the second input may be fixed to zero. -/
theorem of_dioph_unary (R : ℕ → Prop) (h : Dioph {v : Unit → ℕ | R (v ())}) :
    ∃ k, ∃ H : Poly k, ∀ E, R E ↔ ∃ y, eval H E 0 y = 0 := by
  obtain ⟨k, H, hH⟩ := of_dioph (fun E _ => R E)
    (Dioph.reindex_dioph Bool (fun _ => false) h)
  exact ⟨k,H,fun E => hH E 0⟩

/-- One fixed integer-gate circuit works uniformly at every pair of inputs. -/
theorem dioph_gates (R : ℕ → ℕ → Prop)
    (h : Dioph {v : Bool → ℕ | R (v false) (v true)}) :
    ∃ k, ∃ H : Poly k, ∀ E m, R E m ↔
      ∃ x : Wire H → ℚ, Registers.Solves (gates H) x ∧ x (code H) = ↑E ∧
        x (endpoint H) = ↑m ∧ ∀ j, ∃ z : ℤ, x j = ↑z := by
  obtain ⟨k,H,hH⟩ := of_dioph R h
  exact ⟨k,H,fun E m => (hH E m).trans (gates_iff H E m)⟩

end LinearTest.PolyGate

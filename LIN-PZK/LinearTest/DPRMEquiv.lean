import LinearTest.DiophSearch
import LinearTest.DiophMachine

/-!
# The Diophantine and recursively enumerable predicates on finite tuples

Finite tuples are given the standard Mathlib primitive encoding. Nested
pairing is used only as an intermediate code with a primitive recursive
decoder. The input order is arbitrary, including the empty tuple.
-/

namespace LinearTest.DPRM
open Dioph

variable {α : Type} {n : ℕ}

theorem tupleCode_dioph (x : (α → ℕ) → Fin n → ℕ)
    (hx : ∀ i, DiophFn (fun v => x v i)) :
    DiophFn (fun v => tupleCode n (x v)) := by
  induction n with
  | zero => exact const_dioph 0
  | succ n ih =>
    exact pair_dioph (hx 0) (ih (fun v i => x v i.succ) (fun i => hx i.succ))

/-- Closure under arbitrary Diophantine input coordinates on the RE side. -/
theorem re_finite_dioph (h : BoundedAll) [Fintype α]
    {P : (Fin n → ℕ) → Prop} (hp : REPred P)
    (x : (α → ℕ) → Fin n → ℕ) (hx : ∀ i, DiophFn (fun v => x v i)) :
    Dioph (fun v => P (x v)) := by
  unfold REPred at hp
  have he := (hp.comp (tupleDecode_prim n).to_comp).map (Computable.const (0 : ℕ)).to₂
  refine Dioph.ext (domain_dioph h (Partrec.nat_iff.mp he) (tupleCode_dioph x hx)) fun v => ?_
  change (Part.map (fun _ => (0 : ℕ)) (Part.assert (P (tupleDecode n (tupleCode n (x v))))
    (fun _ => Part.some ()))).Dom ↔ P (x v)
  rw [tupleDecode_code]
  exact ⟨fun hv => hv.1, fun hv => ⟨hv, trivial⟩⟩

/-- DPRM for a unary set in exactly the language of the game reduction. -/
theorem unary_iff (h : BoundedAll) (P : ℕ → Prop) :
    Dioph (fun v : Unit → ℕ => P (v ())) ↔ REPred P := by
  exact ⟨fun hp => dioph_re hp (fun z _ => z) (fun _ => Primrec.id), re_dioph h⟩

/-- DPRM for natural number tuples of any arity. -/
theorem fin_iff (h : BoundedAll) (P : (Fin n → ℕ) → Prop) : Dioph P ↔ REPred P :=
  ⟨fun hp => dioph_re hp (fun z => z) (fun i => Primrec.fin_app.comp Primrec.id (Primrec.const i)),
    fun hp => re_finite_dioph h hp (fun z => z) proj_dioph⟩

/-- The equivalence is independent of the chosen order on the variables. -/
theorem indexed_iff (h : BoundedAll) [Fintype α] (e : α ≃ Fin n)
    (P : (α → ℕ) → Prop) : Dioph P ↔ REPred (fun v : Fin n → ℕ => P (v ∘ e)) := by
  constructor
  · intro hp
    exact dioph_re hp (fun v => v ∘ e)
      (fun i => Primrec.fin_app.comp Primrec.id (Primrec.const (e i)))
  · intro hp
    have hw := re_finite_dioph h hp (fun v : α → ℕ => v ∘ e.symm)
      (fun i => proj_dioph (e.symm i))
    simpa only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] using hw

end LinearTest.DPRM

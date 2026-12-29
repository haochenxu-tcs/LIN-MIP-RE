import Descriptor
import Pick

/-!
## The finite lookup table for transformed rows

The only information used to select an expression tree is the arity, the
right-hand side and an eight-bit slot. Quotients and remainders determining
a share's position are computed when constructing this fixed table. The
evaluation uses the original row name and at most four original port names.
-/
namespace PZK
open LinearTest.Game Blocks Labels

private def shareExpr (n : Fin 5) (i : Fin (5*n.val)) : Expr :=
  let col : Fin 4 := ⟨i.val % n.val, by
    have hp : 0 < n.val := by have hi := i.isLt; omega
    exact (Nat.mod_lt _ hp).trans_le (by omega)⟩
  .pair (.col col) (.lit (i.val / n.val))

private def cycleExpr (i : ℕ) : Expr := .pair (.lit 2) (.pair .row (.lit i))

private def slotPlan (n : Fin 5) (t : Bool) : Option (SlotAt n.val) → Plan
  | none => ⟨.lit (Nat.pair 0 0), fun _ => .lit 0, true, false⟩
  | some (.inl i) =>
    let j := if i.val + 1 < 5*n.val then i.val + 1 else 0
    ⟨.pair (.lit 1) (.pair .row (.lit i.val)),
     ![cycleExpr i.val, .pair (.lit 1) (shareExpr n i), cycleExpr j, .lit 0],
     false, if i.val + 1 = 5*n.val then t else false⟩
  | some (.inr p) =>
    let i := p.val.1
    let j := p.val.2
    let a := shareExpr n i
    let b := shareExpr n j
    ⟨.pair (.lit 2) (.pair .row (.pair (.lit i.val) (.lit j.val))),
     ![.pair (.lit 1) a, .pair (.lit 1) b,
       .pair (.lit 3) (.pair (.low a b) (.high a b)), .lit 0], false,false⟩

def plans : Table := fun n t j => slotPlan n t (pick n.val j.val)

variable (G : LCS) (h : ArityFour G) (r : Support G)

private def ar (G : LCS) (h : ArityFour G) (r : Support G) : Fin 5 :=
  ⟨G.arity r.val, Nat.lt_succ_of_le (h _)⟩

private theorem share_eval (i : Ix G r) :
    (shareExpr (ar G h r) i).eval r.val.val (columns G r.val) =
      Names.share (atIndex (data G) r i) := by
  have hm : i.val % G.arity r.val < G.arity r.val := Nat.mod_lt _ (G.positive _)
  simp [shareExpr, Expr.eval, columns, ar, Names.share, atIndex, data, hm]

private theorem next_val (i : Ix G r) :
    (nextIndex (data G) r i).val =
      if i.val + 1 < 5 * G.arity r.val then i.val + 1 else 0 := by
  unfold nextIndex
  change (if e : i.val + 1 < 5 * G.arity r.val then ⟨i.val+1, e⟩
    else (⟨0, _⟩ : Ix G r)).val = _
  split <;> rfl

private theorem record_ext {a b : Record} (e₁ : a.name = b.name)
    (e₂ : ∀ i, a.label i = b.label i) (e₃ : a.single = b.single) (e₄ : a.rhs = b.rhs) :
    a = b := by
  cases a; cases b
  simp only [Record.mk.injEq]
  exact ⟨e₁,funext e₂,e₃,e₄⟩

private theorem slot_eval (s : Option (SlotAt (G.arity r.val))) :
    (slotPlan (ar G h r) (G.rhs r.val) s).run r.val.val (columns G r.val) =
      descriptor G (s.map (Sigma.mk r)) := by
  rcases s with _ | (i | p)
  · refine record_ext rfl (fun i => ?_) rfl rfl
    fin_cases i
    · change 0 = Names.variableCode G (decode G (pin G))
      rw [decode_pin]
      rfl
    all_goals rfl
  · refine record_ext rfl (fun j => ?_) rfl rfl
    fin_cases j
    · change Nat.pair 2 (Nat.pair r.val.val i.val) = Names.variableCode G (decode G (cycle G r i))
      rw [decode_cycle]
      rfl
    · change Nat.pair 1 ((shareExpr (ar G h r) i).eval r.val.val (columns G r.val)) =
        Names.variableCode G (decode G (share G r i))
      rw [decode_share,share_eval]
      rfl
    · change Nat.pair 2 (Nat.pair r.val.val (if i.val + 1 < 5 * G.arity r.val then i.val + 1 else 0)) =
        Names.variableCode G (decode G (cycle G r (nextIndex (data G) r i)))
      rw [decode_cycle,← next_val]
      rfl
    · change 0 = Names.variableCode G (decode G (pin G))
      rw [decode_pin]
      rfl
  · refine record_ext rfl (fun j => ?_) rfl rfl
    fin_cases j
    · change Nat.pair 1 ((shareExpr (ar G h r) p.val.1).eval r.val.val (columns G r.val)) =
        Names.variableCode G (decode G (share G r p.val.1))
      rw [decode_share,share_eval]
      rfl
    · change Nat.pair 1 ((shareExpr (ar G h r) p.val.2).eval r.val.val (columns G r.val)) =
        Names.variableCode G (decode G (share G r p.val.2))
      rw [decode_share,share_eval]
      rfl
    · let a := (shareExpr (ar G h r) p.val.1).eval r.val.val (columns G r.val)
      let b := (shareExpr (ar G h r) p.val.2).eval r.val.val (columns G r.val)
      change Nat.pair 3 (Nat.pair (min a b) (max a b)) =
        Names.variableCode G (decode G (pair G r p))
      dsimp only [a,b]
      rw [decode_pair,share_eval,share_eval]
      rfl
    · change 0 = Names.variableCode G (decode G (pin G))
      rw [decode_pin]
      rfl

theorem readRow_eq (j : ℕ) :
    readRow plans G h j = descriptor G (chosen G j) :=
  slot_eval G h (base G (fun i => LinearTest.Flat.bits (j/256) i.val)) _

end PZK

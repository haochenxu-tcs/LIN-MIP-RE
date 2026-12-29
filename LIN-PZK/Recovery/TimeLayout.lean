import Recovery.TimeLabels

/-! # Binary layout of external names, including vanishing offsets -/
namespace LinearTest.Time
open Matrix

variable {m M : ℕ} {I : Type}

def anyBit (x : Digits m) := fold (fun a b => a || b) m false x

theorem fold_or (s : Bool) (x : Digits m) :
    fold (fun a b => a || b) m s x = false ↔ s = false ∧ read x = 0 := by
  induction m generalizing s with
  | zero => simp [fold,read]
  | succ n ih =>
    rw [fold,ih,read]
    cases s <;> cases x 0 <;> simp

theorem empty_iff (x : Digits m) : anyBit x = false ↔ num x = 0 := by
  rw [anyBit,fold_or,← ZMod.val_eq_zero,num_val]
  simp

/-- A column stores one bit from each of the nine matrix entries. -/
def plane (g : Mat m) (a : ℕ) : Cell := fun i j => (g i j).val.testBit a

theorem plane_matrix (x : Bus Cell m) (k : Fin m) : plane (matrix x) k.val = x k := by
  funext i j
  simp only [plane,matrix_apply,num_val,read_bit]

theorem matrix_plane (g : Mat m) : matrix (fun k : Fin m => plane g k.val) = g := by
  ext i j
  rw [matrix_apply,num_address]
  refine Eq.trans ?_ ((Draw.address m).apply_symm_apply (g i j))
  apply congrArg (Draw.address m)
  funext k
  rw [plane,← Draw.address_bit ((Draw.address m).symm (g i j)) k,Equiv.apply_symm_apply]

/-- Native names use a fixed tag. External names need nine variable
bits per column. On a longer word tape the plane function gives zero
padding automatically. -/
def layout (I : Type) (hm : 0 < m) (hM : m ≤ M) :
    (I ⊕ Draw.GroupAt m) ↪ Bus (I ⊕ Cell) M where
  toFun
    | .inl i => fun _ => .inl i
    | .inr g => fun k => .inr (plane g.val k.val)
  inj' := by
    intro x y h
    have e := congrFun h (⟨0,hm.trans_le hM⟩ : Fin M)
    rcases x with i | g <;> rcases y with j | f
    · exact congrArg Sum.inl (Sum.inl.inj e)
    · contradiction
    · contradiction
    have he : (fun k : Fin m => plane g.val k.val) = fun k : Fin m => plane f.val k.val := by
      funext k
      exact Sum.inr.inj (congrFun h ⟨k.val,k.isLt.trans_le hM⟩)
    exact congrArg Sum.inr (Subtype.ext (by
      rw [← matrix_plane g.val,← matrix_plane f.val,he]))

namespace Program
variable {A : Type}

def present (p : Program A Bool) :=
  p.seq (.report false fun a b => a || b)

variable [Finite A]

def offsetCode (p : Program A Bool) : Program A (Option Cell) :=
  (p.present.both p.cyclic).seq (.table fun z => if z.1 then some z.2 else none)

theorem offsetCode_ok (p : Program A Bool) (x : Bus A m) (k : Fin m) :
    p.offsetCode.eval m x k = if p.run x = 0 then none
      else some (plane (Draw.offset (p.run x)).val k.val) := by
  rw [← cyclic_ok,plane_matrix]
  change (if anyBit (p.eval m x) then some (p.cyclic.eval m x k) else none) = _
  rw [run]
  cases h : anyBit (p.eval m x)
  · rw [if_pos ((empty_iff _).mp h)]
    rfl
  · have hn : num (p.eval m x) ≠ 0 := by
      intro e
      have he := (empty_iff _).mpr e
      rw [h] at he
      contradiction
    rw [if_neg hn]
    rfl

end Program
end LinearTest.Time

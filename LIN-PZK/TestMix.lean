import TestCode
import Recovery.HonTransport
import LinearTest.DrawTape

/-!
# Executable fair mixtures and a finite source table

A bit selects one of two samplers. Each receives its own field of
the remaining bits. The fixed table, listed in numerical tape order,
can be shared by all inputs, even when their alphabets differ.
-/
namespace PZK.TestRun
open LinearTest LinearTest.Parity PZK.TestResample
variable {I J : Type} {a b : ℕ}

def mix (left : Bits a → Test I × ℕ) (right : Bits b → Test I × ℕ)
    (z : Bits (a+b+1)) : Test I × ℕ :=
  let v := if z 0 then left (fun i => z (Fin.castAdd b i).succ)
    else right (fun i => z (Fin.natAdd a i).succ)
  (v.1,v.2 + (a+b+2))

theorem mix_eq (left : Bits a → Test I × ℕ) (right : Bits b → Test I × ℕ)
    {u : Bits a → Test I} {v : Bits b → Test I}
    (hl : ∀ z, (left z).1 = u z) (hr : ∀ z, (right z).1 = v z)
    (z : Bits (a+b+1)) :
    (mix left right z).1 = Draw.mix u v z := by
  change (if z 0 then left (fun i => z (Fin.castAdd b i).succ)
    else right (fun i => z (Fin.natAdd a i).succ)).1 =
    if z 0 then u (fun i => z (Fin.castAdd b i).succ)
      else v (fun i => z (Fin.natAdd a i).succ)
  split
  · apply hl
  · apply hr

theorem mix_le (left : Bits a → Test I × ℕ) (right : Bits b → Test I × ℕ)
    {c d : ℕ} (hl : ∀ z, (left z).2 ≤ c) (hr : ∀ z, (right z).2 ≤ d)
    (z : Bits (a+b+1)) : (mix left right z).2 ≤ c + d + (a+b+2) := by
  unfold mix
  dsimp only
  split
  · exact Nat.add_le_add_right ((hl _).trans (Nat.le_add_right _ _)) _
  · exact Nat.add_le_add_right ((hr _).trans (Nat.le_add_left _ _)) _

def rename (f : I → J) : Test I → Test J
  | .raw l => .raw (l.map fun p => (f p.1,p.2))
  | .mask q => .mask (q.map fun p => (p.1.map (fun r => (f r.1,r.2)),p.2))
  | .second l k => .second (l.map fun p => (f p.1,p.2)) (k.map fun p => (f p.1,p.2))

theorem rename_eq (f : I → J) (v : Test I) : rename f v = Hon.send f v := by
  cases v <;> rfl

def fixed (f : I → J) (w : ℕ) (xs : List (Test I)) (z : Bits a) : Test J × ℕ :=
  let j := ResampleList.decode (List.ofFn z)
  let v := ResampleList.selectRow w (.raw []) xs j.1
  (rename f v.1,j.2 + v.2 + w)

theorem fixed_eq (f : I → J) (w : ℕ) (v : Bits a → Test I) (z : Bits a) :
    (fixed f w (table v) z).1 = Hon.send f (v z) := by
  simp only [fixed,(ResampleList.decode_eq _).1,(ResampleList.selectRow_eq ..).1,
    ResampleList.val_eq,rename_eq]
  change Hon.send f ((table v)[(index a z).val]?.getD _) = _
  rw [table,List.getElem?_ofFn,dif_pos (index a z).isLt,Option.getD_some]
  rw [Fin.eta,Equiv.symm_apply_apply]

def fixedBudget (a w : ℕ) := (a+1)*(2^a+4) + 2^a*(w+3) + w

theorem fixed_le (f : I → J) (w : ℕ) (xs : List (Test I)) (z : Bits a) :
    (fixed f w xs z).2 ≤ fixedBudget a w := by
  have hd := (ResampleList.decode_eq (List.ofFn z)).2
  rw [List.length_ofFn] at hd
  have hi := Binary.val_lt (List.ofFn z)
  rw [← (ResampleList.decode_eq _).1,List.length_ofFn] at hi
  exact Nat.add_le_add_right (Nat.add_le_add hd
    ((ResampleList.selectRow_eq ..).2.trans (Nat.mul_le_mul_right _ hi))) _

end PZK.TestRun

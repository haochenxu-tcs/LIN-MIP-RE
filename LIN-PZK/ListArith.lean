import ListOps
import Arithmetic

/-!
# Arithmetic operations on list codes

A binary index is converted to unary only on the in-bounds branch.
The sum uses a single accumulator bounded by the length of the input
code, with no bound on the numerical values of the individual entries.
-/
namespace Bridge
open Fast
set_option maxHeartbeats 750000
set_option Elab.async false

namespace Lists

theorem size_add (m n : ℕ) : (m+n).size ≤ m.size+n.size+1 := by
  apply Nat.size_le.mpr
  rw [pow_succ]
  have hm := (Nat.lt_size_self m).trans_le (Nat.pow_le_pow_right (by decide : (0:ℕ)<2)
    (Nat.le_add_right m.size n.size))
  have hn := (Nat.lt_size_self n).trans_le (Nat.pow_le_pow_right (by decide : (0:ℕ)<2)
    (Nat.le_add_left n.size m.size))
  omega

theorem sum_length (xs : List ℕ) : xs.sum.bits.length ≤ (encode Nat.bits xs).length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.sum_cons,encode_cons,List.length_append,item_length]
    simp only [Nat.size_eq_bits_len] at *
    have := size_add a xs.sum
    omega

end Lists

namespace W
open Lists

variable {e : Env} {A : Type} {E : A → Word} {xs : e.X → List A} {i : e.X → ℕ}

theorem atFin (h : W e (fun x => encode E (xs x))) (hi : N e i)
    (hb : ∀ x, i x < (xs x).length) : W e (fun x => E ((xs x)[i x]'(hb x))) :=
  h.listGet (hi.unary (h.listLen.bound.below fun x => (hb x).le)) hb

theorem getDefault (h : W e (fun x => encode E (xs x))) (hi : N e i)
    {a : e.X → A} (ha : W e (fun x => E (a x))) :
    W e (fun x => E ((xs x)[i x]?.getD (a x))) := by
  let p := fun x => i x < (xs x).length
  apply W.split (p:=p) (hi.lt h.listLen.bin)
  · have ht := (h.cut p).atFin (i:=fun y : (e.restrict p).X => i y.1) (hi.cut p) (fun y => y.2)
    exact ht.congr fun y => by rw [List.getElem?_eq_getElem y.2]; rfl
  · exact (ha.cut (fun x => ¬ p x)).congr fun y => by
      rw [List.getElem?_eq_none (le_of_not_gt y.2)]; rfl

theorem sum {v : e.X → List ℕ} (h : W e (fun x => encode Nat.bits (v x))) :
    N e (fun x => (v x).sum) := by
  apply h.byList (fun l => l.sum.bits) sum_length
  intro d l b hv hb
  exact (N.add (a:=fun y => (l y).sum) (b:=b) hv hb).congr fun y => by simp

theorem num {v : e.X → List ℕ} (h : W e (fun x => encode Nat.bits (v x))) :
    N e (fun x => PZK.stackNumber (v x)) := by
  have ht : W e (fun x => encode (fun b : Bool => [b]) (PZK.Binary.digits (v x))) := by
    apply h.mapWith (fun _ a => decide (a % 2 = 1))
    intro z d b hb
    exact ((N.mod (a:=b) hb (.const 2)).eq (.const 1))
  exact ht.unbox.value.congr fun x => congrArg Nat.bits (PZK.Binary.digits_val (v x))

theorem countTrue {v : e.X → Word} (h : W e (fun x => encode (fun b : Bool => [b]) (v x))) :
    N e (fun x => (v x).count true) :=
  (h.count (a:=fun _ => true) (by intro a b he; simpa using he) (.const [true])).bin

theorem findBool {v : e.X → Word} (h : W e (fun x => encode (fun b : Bool => [b]) (v x))) :
    N e (fun x => (v x).idxOf true) := h.unbox.firstTrue.bin

end W
end Bridge

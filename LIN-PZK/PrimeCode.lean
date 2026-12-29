import MessagePolynomial
import Mathlib.Algebra.Field.ZMod

/-! A prime-field variant of (23) with a completely arithmetic evaluation function.
Its input digits and positions have radix N while its output symbols have radix p. -/

namespace PZK.Message

open Finset

def evalNat (N p k Y j : ℕ) : ℕ :=
  (∑ i ∈ range k, (Y / N^i % N) * j^i) % p

theorem evalNat_lt {p : ℕ} (hp : 0 < p) (N k Y j : ℕ) :
    evalNat N p k Y j < p := Nat.mod_lt _ hp

theorem evalNat_cast (N p : ℕ) [NeZero N] [Fact p.Prime] (k Y : ℕ) (j : Fin N) :
    (evalNat N p k Y j.val : ZMod p) =
    Polynomial.eval (j.val : ZMod p) (poly (fun a : Fin N => (a.val : ZMod p)) k Y) := by
  rw [evalNat, ZMod.natCast_mod]
  rw [poly_eval (fun a : Fin N => (a.val : ZMod p)) k Y j]
  simp [radix, digit, Nat.cast_sum]

theorem primeDistance (N p : ℕ) [Fact p.Prime] (hN : 0 < N) (h : N < p)
    (k Y E : ℕ) (hY : Y < N^k) (hE : E < N^k) (hne : Y ≠ E) :
    (univ.filter (fun j : Fin N =>
      evalNat N p k Y j.val = evalNat N p k E j.val)).card < k := by
  letI : NeZero N := ⟨hN.ne'⟩
  have hf : Function.Injective (fun a : Fin N => (a.val : ZMod p)) := by
    intro a b eq
    apply Fin.ext
    have ha := ZMod.val_natCast_of_lt (a.isLt.trans h)
    have hb := ZMod.val_natCast_of_lt (b.isLt.trans h)
    exact ha.symm.trans ((congrArg ZMod.val eq).trans hb)
  apply evaluation_bound hf hY hE hne
  intro j hj
  exact (evalNat_cast N p k Y j).symm.trans ((congrArg (Nat.cast : ℕ → ZMod p)
    (mem_filter.mp hj).2).trans (evalNat_cast N p k E j))

end PZK.Message

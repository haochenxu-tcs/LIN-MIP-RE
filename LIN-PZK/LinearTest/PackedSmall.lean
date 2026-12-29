import LinearTest.DiophBits
import LinearTest.BlockBits

/-!
# Diophantine bounds for packed tuples

Each base digit has k data bits.  There are k+1 further bits in each
block, so a product of two data digits cannot carry to a neighbor.
-/
namespace LinearTest.DPRM
open Dioph

theorem base_gt (k : ℕ) : 1 < base k :=
  Nat.one_lt_pow (by omega) (by decide)

theorem base_big (k : ℕ) : 2^k < base k :=
  Nat.pow_lt_pow_right (by decide) (by omega)

theorem small_iff {n k v : ℕ} :
    Small n k v ↔ v < base k ^ n ∧ ∀ i < n, digit (base k) v i < 2^k :=
  fits_iff (m := k+k+1) (k := k) rfl rfl (by omega) (base_big k).le

variable {α : Type} {n k b c v : (α → ℕ) → ℕ}

theorem base_dioph (hk : DiophFn k) : DiophFn (fun a => base (k a)) :=
  pow_dioph (const_dioph 2) (add_dioph (add_dioph hk hk) (const_dioph 1))

theorem ones_dioph (hn : DiophFn n) (hb : DiophFn b) (h : ∀ a, 1 < b a) :
    DiophFn (fun a => ones (n a) (b a)) := by
  simp_rw [fun a => ones_eq (n a) (h a)]
  exact div_dioph (sub_dioph (pow_dioph hb hn) (const_dioph 1)) (sub_dioph hb (const_dioph 1))

theorem fits_dioph (hn : DiophFn n) (hb : DiophFn b) (hc : DiophFn c) (hv : DiophFn v)
    (h : ∀ a, 1 < b a) : Dioph (fun a => Fits (n a) (b a) (c a) (v a)) :=
  bits_dioph hv (mul_dioph (sub_dioph hc (const_dioph 1)) (ones_dioph hn hb h))

theorem small_dioph (hn : DiophFn n) (hk : DiophFn k) (hv : DiophFn v) :
    Dioph (fun a => Small (n a) (k a) (v a)) :=
  fits_dioph hn (base_dioph hk) (pow_dioph (const_dioph 2) hk) hv (fun _ => base_gt _)

end LinearTest.DPRM

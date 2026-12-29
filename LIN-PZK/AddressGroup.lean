import LinearTest.DrawLift
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.Ring

/-!
# The external address group (Lemma 2.11)

For L = 2^d the coefficient ring has modulus 2L. The integral reduction
is onto by elementary row operations. Scaling the first row splits the
invertible matrices into a unit and a determinant-one matrix, so the
uniform acceptance probability in the reference library gives the exact
order. We construct the address map directly by completing eight entries
to a determinant-one matrix.
-/

namespace PZK.AddressGroup
open Matrix LinearTest.Draw
open scoped MatrixGroups Matrix

theorem surjective (d : ℕ) : Function.Surjective (reduction (d+1)) :=
  reduction_surjective (Nat.succ_pos _)

private theorem unit_count (d : ℕ) :
    Fintype.card (Residue (d+1))ˣ = 2^d := by
  unfold Residue
  rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ Nat.prime_two]
  simp

private theorem matrix_count (d : ℕ) :
    Fintype.card (Mat (Residue (d+1))) = (2^(d+1))^9 := by
  change Fintype.card (Fin 3 → Fin 3 → ZMod (2^(d+1))) = _
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul]

/-- Exactly 168 group elements per external address. -/
theorem card (d : ℕ) :
    Fintype.card (GroupAt (d+1)) = 168 * (2^d)^8 := by
  classical
  have h := fraction (Nat.succ_pos d)
  rw [mean_accept, Fintype.card_congr (LinearTest.Draw.split (Residue (d+1))),
    Fintype.card_prod, unit_count, matrix_count] at h
  rw [div_eq_div_iff (by positivity) (by norm_num)] at h
  have hint : 2^d * Fintype.card (GroupAt (d+1)) * 64 = 21 * (2^(d+1))^9 := by
    exact_mod_cast h
  apply Nat.mul_left_cancel (by positivity : 0 < 2^d)
  apply Nat.mul_right_cancel (by decide : 0 < 64)
  rw [hint, pow_succ 2 d]
  ring

abbrev Index (d : ℕ) := Fin ((2^d)^8)
abbrev Alphabet (d : ℕ) := Residue (d+1)

/-- Read eight digits in base L, each as an even residue modulo 2L. -/
def entries (d : ℕ) (i : Index d) (k : Fin 8) : Alphabet d :=
  2 * ((finFunctionFinEquiv.symm i k).val : Alphabet d)

theorem entry_formula (d : ℕ) (i : Index d) (k : Fin 8) :
    (entries d i k).val = 2 * (i.val / (2^d)^k.val % (2^d)) := by
  unfold entries
  rw [← Nat.cast_ofNat (n := 2) (R := Alphabet d), ← Nat.cast_mul]
  apply ZMod.val_cast_of_lt
  rw [pow_succ' 2 d]
  exact Nat.mul_lt_mul_of_pos_left (finFunctionFinEquiv.symm i k).isLt (by decide)

theorem entries_injective (d : ℕ) : Function.Injective (entries d) := by
  intro i j h
  apply finFunctionFinEquiv.symm.injective
  funext k
  apply Fin.ext
  have he := congrArg ZMod.val (congrFun h k)
  rw [entry_formula,entry_formula] at he
  exact Nat.mul_left_cancel (by decide : 0 < 2) he

@[simp] theorem entries_zero (d : ℕ) (k : Fin 8) : entries d 0 k = 0 := by
  apply ZMod.val_injective
  simp [entry_formula]

private theorem even_entry (d : ℕ) (i : Index d) (k : Fin 8) :
    reduce (Nat.succ_pos d) (entries d i k) = 0 := by
  unfold entries
  rw [map_mul, map_ofNat, show (2 : ZMod 2) = 0 by decide, zero_mul]

/-- Fill the final position so that the upper left 2 by 2 minor is the
coefficient of that position in the determinant expansion. -/
def minor {R : Type} [CommRing R] (u : Fin 8 → R) : R :=
  (1 + u 0) * (1 + u 4) - u 1 * u 3

def remainder {R : Type} [CommRing R] (u : Fin 8 → R) : R :=
  -((1 + u 0) * u 5 * u 7) + u 1 * u 5 * u 6 + u 2 * u 3 * u 7 -
    u 2 * (1 + u 4) * u 6

def fill {R : Type} [CommRing R] (u : Fin 8 → R) (z : R) : Mat R :=
  !![1 + u 0, u 1, u 2; u 3, 1 + u 4, u 5; u 6, u 7, z]

theorem det_fill {R : Type} [CommRing R] (u : Fin 8 → R) (z : R) :
    (fill u z).det = minor u * z + remainder u := by
  simp [fill, det_fin_three, minor, remainder]
  ring

theorem minor_unit (d : ℕ) (i : Index d) : IsUnit (minor (entries d i)) := by
  rw [unit_mod_two (Nat.succ_pos d)]
  simp only [minor, map_sub, map_mul, map_add, map_one, even_entry, add_zero,
    mul_one, mul_zero, sub_zero]
  exact isUnit_one

def last (d : ℕ) (i : Index d) : Alphabet d :=
  (minor (entries d i))⁻¹ * (1 - remainder (entries d i))

/-- A concrete injective map. Its image reduces to the identity modulo 2. -/
def φ (d : ℕ) (i : Index d) : GroupAt (d+1) :=
  ⟨fill (entries d i) (last d i), by
    rw [det_fill, last, ← mul_assoc, ZMod.mul_inv_of_unit _ (minor_unit d i),
      one_mul, sub_add_cancel]⟩

theorem φ_injective (d : ℕ) : Function.Injective (φ d) := by
  intro i j h
  have he (a b : Fin 3) := congrArg (fun M : GroupAt (d+1) => M.val a b) h
  apply entries_injective d
  funext k
  fin_cases k
  · exact add_left_cancel (show 1 + entries d i 0 = 1 + entries d j 0 from he 0 0)
  · exact he 0 1
  · exact he 0 2
  · exact he 1 0
  · exact add_left_cancel (show 1 + entries d i 4 = 1 + entries d j 4 from he 1 1)
  · exact he 1 2
  · exact he 2 0
  · exact he 2 1

@[simp] theorem φ_zero (d : ℕ) : φ d 0 = 1 := by
  apply Subtype.ext
  change fill (entries d 0) (last d 0) = (1 : Mat (Alphabet d))
  have hlast : last d 0 = 1 := by simp [last,minor,remainder,ZMod.inv_one]
  rw [hlast]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [fill, Matrix.one_apply]

end PZK.AddressGroup

import BitCost
import Uniform

/-! A self-delimiting numerical name for any finite sequence of natural numbers.
Read the bits least significant first. A letter n is represented by n ones and
a zero. One final high bit preserves the length, even for trailing zeros. -/

namespace PZK.ScanDigits
open PZK.Binary

def put (n y : ℕ) := (2^n - 1) + 2^n*(2*y)

theorem put_zero (y : ℕ) : put 0 y = 2*y := by simp [put]

theorem put_succ (n y : ℕ) : put (n+1) y = 1 + 2 * put n y := by
  have hp : 0 < 2^n := Nat.pow_pos (by decide)
  rw [put, put, pow_succ', mul_assoc 2 (2^n)]
  omega

theorem put_inj {n m a b : ℕ} (h : put n a = put m b) : n = m ∧ a = b := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => rw [put_zero, put_zero] at h; omega
    | succ m => rw [put_zero, put_succ] at h; omega
  | succ n ih =>
    cases m with
    | zero => rw [put_succ, put_zero] at h; omega
    | succ m =>
      rw [put_succ, put_succ] at h
      obtain ⟨hn,ha⟩ := ih (m := m) (by omega)
      exact ⟨congrArg Nat.succ hn, ha⟩

def encode (w : List ℕ) : ℕ := w.foldr put 1

@[simp] theorem encode_nil : encode [] = 1 := rfl
@[simp] theorem encode_cons (n : ℕ) (w : List ℕ) : encode (n :: w) = put n (encode w) := rfl

private theorem put_lower (n y : ℕ) (hy : 1 ≤ y) : 2 ≤ put n y := by
  induction n with
  | zero => rw [put_zero]; omega
  | succ n ih => rw [put_succ]; omega

theorem encode_pos (w : List ℕ) : 1 ≤ encode w := by
  induction w with
  | nil => exact le_rfl
  | cons n w ih => exact le_trans (by decide : 1 ≤ 2) (put_lower n _ ih)

theorem encode_injective : Function.Injective encode := by
  intro w
  induction w with
  | nil =>
    intro v h
    cases v with
    | nil => rfl
    | cons m v =>
      rw [encode_nil, encode_cons] at h
      have := put_lower m _ (encode_pos v)
      omega
  | cons n w ih =>
    intro v h
    cases v with
    | nil =>
      rw [encode_nil, encode_cons] at h
      have := put_lower n _ (encode_pos w)
      omega
    | cons m v =>
      obtain ⟨hn,hv⟩ := put_inj (n := n) (m := m) (a := encode w) (b := encode v) h
      rw [hn, ih hv]

open Primrec in
theorem encode_pr : Primrec encode := by
  let step (_ : List ℕ) (p : ℕ × ℕ) := put p.1 p.2
  have hp : Primrec₂ (fun x y : ℕ => x^y) := Primrec₂.unpaired'.mp Nat.Primrec.pow
  have h2 : Primrec (fun p : List ℕ × ℕ × ℕ => 2^p.2.1) :=
    hp.comp (const 2) (fst.comp snd)
  have hs : Primrec₂ step := Primrec₂.mk (nat_add.comp
    (nat_sub.comp h2 (const 1)) (nat_mul.comp h2 (nat_mul.comp (const 2) (snd.comp snd))))
  exact list_foldr .id (const 1) hs

def bits : List ℕ → List Bool
  | [] => [true]
  | n :: w => List.replicate n true ++ false :: bits w

theorem val_put (n : ℕ) (w : List Bool) :
    val (List.replicate n true ++ false :: w) = put n (val w) := by
  induction n with
  | zero => simp [val,put_zero]
  | succ n ih => simp [List.replicate_succ,val,put_succ,ih]

theorem bits_val (w : List ℕ) : val (bits w) = encode w := by
  induction w with
  | nil => rfl
  | cons n w ih => rw [bits,val_put,ih,encode_cons]

theorem bits_length (w : List ℕ) {a : ℕ} (h : ∀ n ∈ w, n < a) :
    (bits w).length ≤ (a+1)*w.length+1 := by
  induction w with
  | nil => simp [bits]
  | cons n w ih =>
    have hn := h n (by simp)
    have ht := ih (fun i hi => h i (by simp [hi]))
    simp only [bits,List.length_append,List.length_replicate,List.length_cons,Nat.mul_succ]
    omega

theorem encode_size (w : List ℕ) {a : ℕ} (h : ∀ n ∈ w, n < a) :
    (encode w).size ≤ (a+1)*w.length+1 := by
  rw [← bits_val]
  exact (size_val _).trans (bits_length w h)

end PZK.ScanDigits

import InputBinding
import AddressSize

/-! Numerical access to the prime-field variant of §3.1. The least admissible
level is computed by a bounded search. All numerical projections, including
the 19 local inputs, are primitive recursive jointly in the input length,
the input integer, the sampled position and the requested coordinate. -/

namespace PZK.Input
open Primrec PZK.Address

theorem level_upper (m : ℕ) : level m ≤ m+1 := by
  apply minimal (by omega)
  exact (show 2*m ≤ 8*(m+1) by omega).trans
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0 < 2)))

/-- Search for the last level at which the capacity is insufficient.
The default 0 makes the answer 1 even for the empty input. -/
def boundedLevel (m : ℕ) : ℕ :=
  Nat.findGreatest (fun k => 2^(8*k) * (8*k) < 2*m) m + 1

theorem boundedLevel_eq (m : ℕ) : boundedLevel m = level m := by
  have hpos := first m
  have hmax := level_upper m
  suffices Nat.findGreatest (fun k => 2^(8*k) * (8*k) < 2*m) m = level m - 1 by
    rw [boundedLevel, this]
    omega
  apply Nat.findGreatest_eq_iff.mpr
  refine ⟨by omega, ?_, ?_⟩
  · intro hne
    by_contra! h
    have := minimal (k := level m - 1) (by omega) h
    omega
  · intro k hk _
    apply not_lt_of_ge
    have h : 8 * level m ≤ 8*k := by omega
    exact (enough m).trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) h) h)

theorem boundedLevel_pr : Primrec boundedLevel := by
  have hg : Primrec (fun p : ℕ × ℕ => 8*p.2) := nat_mul.comp (const 8) snd
  have hp : PrimrecRel (fun m k : ℕ => 2^(8*k) * (8*k) < 2*m) :=
    nat_lt.comp (nat_mul.comp (power_pr.comp (const 2) hg) hg)
      (nat_mul.comp (const 2) fst)
  exact nat_add.comp (nat_findGreatest Primrec.id hp) (const 1)

theorem level_pr : Primrec level := boundedLevel_pr.of_eq boundedLevel_eq

theorem side_pr : Primrec side := power_pr.comp (const 2) level_pr

theorem count_pr : Primrec count :=
  power_pr.comp (const 2) (nat_mul.comp (const 8) level_pr)

theorem length_pr : Primrec fun m => count m / 2 :=
  nat_div.comp count_pr (const 2)

theorem field_pr : Primrec fun m => modulus (count m) :=
  modulus_pr.comp count_pr

noncomputable section

def symbolDigitNat (L E j i : ℕ) : ℕ := Message.digit L (symbol L E j) i

def actualNat (L E j a : ℕ) : ℕ :=
  if a = 0 then E else if a = 1 then L else
  if a < 10 then Message.digit L j (a-2) else symbolDigitNat L E j (a-10)

theorem digit_eq {L : ℕ} [NeZero L] (j : Fin (L^8)) (i : Fin 8) :
    Message.digit L j.val i.val = (AddressDigits.digit j i).val :=
  (ZMod.val_natCast L _).symm

theorem symbolDigit_eq {L : ℕ} [NeZero L] (s : ℕ) (i : Fin 9) :
    Message.digit L s i.val = (AddressDigits.symbolDigit (L := L) s i).val :=
  (ZMod.val_natCast L _).symm

theorem symbolDigitNat_eq {L : ℕ} [NeZero L] (E : ℕ) (j : Fin (L^8)) (i : Fin 9) :
    symbolDigitNat L E j.val i.val = (letter E j i).val :=
  symbolDigit_eq (symbol L E j.val) i

theorem actualNat_eq {L : ℕ} (E : ℕ) (j : Fin (L^8)) (a : Fin 19) :
    actualNat L E j.val a.val = actual E j a := rfl

section
variable {α : Type} [Primcodable α] {L m E j i : α → ℕ}

theorem digit_pr (hL : Primrec L) (hj : Primrec j) (hi : Primrec i) :
    Primrec (fun a => Message.digit (L a) (j a) (i a)) :=
  nat_mod.comp (nat_div.comp hj (power_pr.comp hL hi)) hL

theorem symbol_pr (hL : Primrec L) (hE : Primrec E) (hj : Primrec j) :
    Primrec (fun a => symbol (L a) (E a) (j a)) := by
  have hN := power_pr.comp hL (const 8)
  exact eval_pr hN (modulus_pr.comp hN) (nat_div.comp hN (const 2)) hE hj

theorem symbolDigit_pr (hL : Primrec L) (hE : Primrec E) (hj : Primrec j) (hi : Primrec i) :
    Primrec (fun a => symbolDigitNat (L a) (E a) (j a) (i a)) :=
  digit_pr hL (symbol_pr hL hE hj) hi

theorem actualNat_pr (hL : Primrec L) (hE : Primrec E) (hj : Primrec j) (hi : Primrec i) :
    Primrec (fun a => actualNat (L a) (E a) (j a) (i a)) :=
  Primrec.ite (Primrec.eq.comp hi (const 0)) hE
    (Primrec.ite (Primrec.eq.comp hi (const 1)) hL
      (Primrec.ite (nat_lt.comp hi (const 10))
        (digit_pr hL hj (nat_sub.comp hi (const 2)))
        (symbolDigit_pr hL hE hj (nat_sub.comp hi (const 10)))))

theorem symbolAt_pr (hm : Primrec m) (hE : Primrec E) (hj : Primrec j) :
    Primrec fun a => symbol (side (m a)) (E a) (j a) :=
  symbol_pr (side_pr.comp hm) hE hj

theorem digitAt_pr (hm : Primrec m) (hj : Primrec j) (hi : Primrec i) :
    Primrec fun a => Message.digit (side (m a)) (j a) (i a) :=
  digit_pr (side_pr.comp hm) hj hi

theorem symbolDigitAt_pr (hm : Primrec m) (hE : Primrec E) (hj : Primrec j)
    (hi : Primrec i) :
    Primrec fun a => symbolDigitNat (side (m a)) (E a) (j a) (i a) :=
  symbolDigit_pr (side_pr.comp hm) hE hj hi

theorem actualAt_pr (hm : Primrec m) (hE : Primrec E) (hj : Primrec j) (hi : Primrec i) :
    Primrec fun a => actualNat (side (m a)) (E a) (j a) (i a) :=
  actualNat_pr (side_pr.comp hm) hE hj hi

end

/-- A single primitive recursive function of the four unrestricted numerical inputs. -/
theorem coordinates_pr :
    Primrec fun x : ℕ × ℕ × ℕ × ℕ => actualNat (side x.1) x.2.1 x.2.2.1 x.2.2.2 :=
  actualAt_pr fst (fst.comp snd) (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd))

end
end PZK.Input

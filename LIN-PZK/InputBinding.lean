import InputPredicate
import InputDecode
import TupleShared

/-!
## Binding the local arithmetic certificates to the external integer

The halting test is fixed. Its tuple has 19 inputs, including the candidate
program and radix. The last 17 are read only through grand totals of radix
digits. Their consistency with the sampled address and symbol is enforced
externally by the carry tests.
-/
noncomputable section
namespace PZK.Input
open AddressDigits Finset
open scoped Classical
set_option maxHeartbeats 1000000

def template := PZK.Tuple.template R enumerable

variable {L : ℕ} [NeZero L]

def received (L E : ℕ) (j : Fin (L^8)) := symbol L E j.val
def letter (E : ℕ) (j : Fin (L^8)) (i : Fin 9) :=
  symbolDigit (L := L) (received L E j) i

theorem small (hL : 2 ≤ L) (E : ℕ) (j : Fin (L^8)) : received L E j < L^9 := by
  obtain ⟨hp,_,hu⟩ := modulus_spec (NeZero.pos (L^8))
  exact symbolBound hL _ ((Message.evalNat_lt hp.pos _ _ _ _).trans_le hu)

def actual (E : ℕ) (j : Fin (L^8)) (a : Fin 19) : ℕ :=
  if a.val = 0 then E else if a.val = 1 then L else
  if a.val < 10 then (j.val / L^(a.val-2)) % L else
    (received L E j / L^(a.val-10)) % L

theorem actual_pos (E : ℕ) (j : Fin (L^8)) (i : Fin 8) :
    actual E j (pos i) = (digit j i).val := by
  simp only [actual,pos,digit,ZMod.val_natCast]
  rw [if_neg (by omega),if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel_left]

theorem actual_sym (E : ℕ) (j : Fin (L^8)) (i : Fin 9) :
    actual E j (sym i) = (letter E j i).val := by
  simp only [actual,sym,letter,symbolDigit,ZMod.val_natCast]
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel_left]

theorem actual_R {E : ℕ} (hL : 2 ≤ L) (hE : E < (L^8)^(L^8/2)) (h : Halt E)
    (j : Fin (L^8)) : R (actual E j) := by
  have hp : read pos (actual E j) = j.val := by
    unfold read
    simp only [actual_pos, show actual E j 1 = L from rfl]
    exact reconstructNat j
  have hs : read sym (actual E j) = received L E j := by
    unfold read
    simp only [actual_sym, show actual E j 1 = L from rfl]
    exact symbolNat _ (small hL E j)
  refine ⟨⟨hE,?_⟩,h⟩
  rw [hp,hs]
  rfl

/-- The candidate in each local tuple is read against the same nonzero
scale d and the same value X. No consistency of private auxiliary
registers between two different positions is required. -/
def Witness (E : ℕ) (z : ZMod L → ℝ) (d D X : ℝ) (j : Fin (L^8)) : Prop :=
  ∃ x : Tuple, R x ∧ X = d * x 0 ∧ D = d * x 1 ∧
    (∀ i, z (digit j i) = d * x (pos i)) ∧
    (∀ i, z (letter E j i) = d * x (sym i))

private theorem cancel {a b : ℕ} {d : ℝ} (hd : d ≠ 0)
    (h : d * a = d * (b : ℝ)) : a = b :=
  Nat.cast_injective (R := ℝ) (mul_left_cancel₀ hd h)

variable {E : ℕ} {z : ZMod L → ℝ} {d D X : ℝ}

theorem identify (hL : 2 ≤ L) (hd : d ≠ 0) (hD : D = L*d) (j : Fin (L^8))
    (hw : Witness E z d D X j)
    (hp : ∀ i, z (digit j i) = d * (digit j i).val)
    (hs : ∀ i, z (letter E j i) = d * (letter E j i).val) :
    ∃ Y : ℕ, X = d * Y ∧ Y < (L^8)^(L^8/2) ∧ Halt Y ∧
      received L Y j = received L E j := by
  obtain ⟨x,⟨⟨hb,he⟩,hx⟩,hX,hl,ha,hc⟩ := hw
  have hl' : x 1 = L := cancel hd (hl.symm.trans (hD.trans (mul_comm _ _)))
  have p (i) : x (pos i) = (digit j i).val := cancel hd ((ha i).symm.trans (hp i))
  have s (i) : x (sym i) = (letter E j i).val := cancel hd ((hc i).symm.trans (hs i))
  have rp : read pos x = j.val := by
    simp only [read,p,hl']
    exact reconstructNat j
  have rs : read sym x = received L E j := by
    simp only [read,s,hl']
    exact symbolNat _ (small hL E j)
  rw [hl'] at hb
  rw [rs,hl',rp] at he
  exact ⟨x 0,hX,hb,hx,he.symm⟩

theorem binding (hL : 2 ≤ L) (hE : E < (L^8)^(L^8/2)) (hd : d ≠ 0) (hD : D = L*d)
    {P : Fin (L^8) → Prop} (hw : ∀ j, P j → Witness E z d D X j)
    (hm : (univ.filter (fun j => P j ∧
      (∀ i, z (digit j i) = d * (digit j i).val) ∧
      (∀ i, z (letter E j i) = d * (letter E j i).val))).card > L^8 / 2) :
    Halt E ∧ X = d * E := by
  obtain ⟨j,hj⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt hm)
  obtain ⟨ht,ha,hb⟩ := (mem_filter.mp hj).2
  obtain ⟨Y,hY,hy,hh,_⟩ := identify hL hd hD j (hw j ht) ha hb
  have hye : Y = E := by
    by_contra hn
    obtain ⟨hp,hl,_⟩ := modulus_spec (NeZero.pos (L^8))
    letI : Fact (modulus (L^8)).Prime := ⟨hp⟩
    have hlt := Message.primeDistance _ _ (NeZero.pos (L^8)) hl _ _ _ hy hE hn
    apply (not_le_of_gt hlt)
    apply le_trans hm.le
    apply card_le_card
    intro k hk
    obtain ⟨ht',ha',hb'⟩ := (mem_filter.mp hk).2
    obtain ⟨Y',hY',_,_,he'⟩ := identify hL hd hD k (hw k ht') ha' hb'
    have : Y = Y' := cancel hd (hY.symm.trans hY')
    subst Y'
    exact mem_filter.mpr ⟨mem_univ _,he'⟩
  subst Y
  exact ⟨hh,hY⟩

end PZK.Input

import AddressDigitsSupport

/-!
## Sampling the parameters with fair tapes

For `L = 2^k`, a position takes `8*k` bits, a single residue takes `k`,
and an independent pair of a position and a residue takes `9*k`.
The actual tape-to-index operation reads least significant bits first.
-/
namespace PZK.AddressDigits
open Finset
open scoped BigOperators

def number : (n : ℕ) → (Fin n → Bool) → ℕ
  | 0, _ => 0
  | n+1, b => (b 0).toNat + 2 * number n (fun i => b i.succ)

theorem number_lt (n : ℕ) (b : Fin n → Bool) : number n b < 2^n := by
  induction n with
  | zero => simp [number]
  | succ n ih =>
    have ht := ih (fun i => b i.succ)
    rw [number,pow_succ]
    cases b 0 <;> simp <;> omega

theorem number_inj (n : ℕ) : Function.Injective (number n) := by
  induction n with
  | zero => exact fun _ _ _ => funext fun i => Fin.elim0 i
  | succ n ih =>
    intro b c he
    rw [number,number] at he
    have hm : b 0 = c 0 ∧ number n (fun i => b i.succ) = number n (fun i => c i.succ) := by
      cases hb : b 0 <;> cases hc : c 0 <;>
        simp [hb,hc] at he <;> first | omega | exact ⟨rfl,by omega⟩
    funext i
    exact Fin.cases hm.1 (fun j => congrFun (ih hm.2) j) i

def readTape (n : ℕ) (b : Fin n → Bool) : Fin (2^n) := ⟨number n b,number_lt n b⟩

theorem tape_bijective (n : ℕ) : Function.Bijective (readTape n) := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨fun _ _ e => number_inj n (congrArg Fin.val e),by simp [Fintype.card_fun]⟩

variable {k L : ℕ} [NeZero L]

omit [NeZero L] in
private theorem pow_eight (h : L = 2^k) : 2^(8*k) = L^8 := by
  rw [h,← pow_mul,Nat.mul_comm]

omit [NeZero L] in
def positionTape (h : L = 2^k) (b : Fin (8*k) → Bool) : Position L :=
  Fin.cast (pow_eight h) (readTape _ b)

def digitTape (h : L = 2^k) (b : Fin k → Bool) : ZMod L :=
  ZMod.finEquiv L (Fin.cast h.symm (readTape _ b))

private def splitTape (h : L = 2^k) : Fin (2^(9*k)) ≃ Position L × ZMod L :=
  ((finCongr (show 2^(9*k) = L^8 * L by
    rw [show 9*k = 8*k + k from by omega,pow_add,pow_eight h,h])).trans
    finProdFinEquiv.symm).trans (Equiv.prodCongr (Equiv.refl _) (ZMod.finEquiv L).toEquiv)

def addTape (h : L = 2^k) (b : Fin (9*k) → Bool) : Position L × ZMod L :=
  splitTape h (readTape _ b)

omit [NeZero L] in
theorem position_law (h : L = 2^k) (f : Position L → ℝ) :
    (𝔼 b, f (positionTape h b)) = 𝔼 j, f j :=
  Fintype.expect_equiv
    ((Equiv.ofBijective _ (tape_bijective _)).trans (finCongr (pow_eight h)))
    _ _ (fun _ => rfl)

theorem digit_law (h : L = 2^k) (f : ZMod L → ℝ) :
    (𝔼 b, f (digitTape h b)) = 𝔼 a, f a :=
  Fintype.expect_equiv
    (((Equiv.ofBijective _ (tape_bijective _)).trans (finCongr h.symm)).trans
      (ZMod.finEquiv L).toEquiv) _ _ (fun _ => rfl)

/-- Exact sampling of the full joint law, with any selected second-input map. -/
theorem addition_law (h : L = 2^k) (c : Position L → ZMod L) (f : AddData L → ℝ) :
    (𝔼 b, f (addData (addTape h b).2 (c (addTape h b).1))) =
      𝔼 j, 𝔼 a, f (addData a (c j)) := by
  refine (Fintype.expect_equiv
    ((Equiv.ofBijective _ (tape_bijective _)).trans (splitTape h)) _
    (fun w => f (addData w.2 (c w.1))) (fun _ => rfl)).trans ?_
  rw [← univ_product_univ, expect_product]

end PZK.AddressDigits

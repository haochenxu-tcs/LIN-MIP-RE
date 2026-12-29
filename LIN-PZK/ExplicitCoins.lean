import InputMixture
import AddressDigitsTape
import LinearTest.BitTable

/-! The low four bits select the branch. The next eight radix digits are
the position, and the last radix digit is the independent addend. -/
noncomputable section
namespace PZK.Input.Index
open LinearTest LinearTest.Parity

def branchIndex : Fin 16 ≃ Kind16 :=
  (finSuccEquiv 15).trans (Equiv.optionCongr
    ((finSuccEquiv 14).trans (Equiv.optionCongr (finSuccEquiv 13))))

variable (w : Instance)

theorem lottery_size : 2^(4 + 9*Address.level w.m) = (w.L * w.L^8) * 16 := by
  rw [pow_add,Nat.mul_comm (2^4), ← Nat.pow_succ',Instance.L,Address.side,← pow_mul]
  rw [Nat.mul_comm (Address.level w.m) 9]
  rfl

def lottery : Fin (2^(4 + 9*Address.level w.m)) ≃ Kind16 × Pos w × Digit w :=
  let pair : Fin (w.L * w.L^8) ≃ Pos w × Digit w :=
    finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans
      (Equiv.prodCongr (Equiv.refl _) (ZMod.finEquiv w.L).toEquiv))
  (finCongr (lottery_size w)).trans (finProdFinEquiv.symm.trans
    ((Equiv.prodComm _ _).trans (Equiv.prodCongr branchIndex pair)))

private theorem val_digit {n : ℕ} [NeZero n] (i : Fin n) :
    (ZMod.finEquiv n i).val = i.val := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n => rfl

theorem lottery_fields (x : Fin (2^(4 + 9*Address.level w.m))) :
    (lottery w x).1 = branchIndex ⟨x.val % 16,Nat.mod_lt _ (by decide)⟩ ∧
    (lottery w x).2.1.val = x.val / 16 % w.L^8 ∧
    (lottery w x).2.2.val = x.val / 16 / w.L^8 := by
  exact ⟨rfl,rfl,val_digit _⟩

theorem number_bits (k b : ℕ) (h : b < 2^k) :
    AddressDigits.number k (fun i => Flat.bits b i.val) = b := by
  induction k generalizing b with
  | zero =>
    rw [pow_zero] at h
    exact (Nat.eq_zero_of_le_zero (by omega : b ≤ 0)).symm
  | succ k ih =>
    have hl : b/2 < 2^k := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
      (by rwa [← pow_succ])
    have he : (fun i : Fin k => Flat.bits b i.succ.val) =
        (fun i : Fin k => Flat.bits (b/2) i.val) := by
      funext i
      simp only [Flat.bits,Nat.testBit_to_div_mod,Fin.val_succ,
        Nat.div_div_eq_div_mul,pow_succ']
    rw [AddressDigits.number,he,ih (b/2) hl]
    have hd : (Flat.bits b 0).toNat = b % 2 := by
      simp only [Flat.bits,Nat.testBit_to_div_mod,pow_zero,Nat.div_one]
      by_cases hm : b % 2 = 1
      · simp [hm]
      · simp [show b%2 = 0 by omega]
    exact (congrArg (· + 2 * (b/2)) hd).trans (Nat.mod_add_div b 2)

def coinTape : Bits (4 + 9*Address.level w.m) ≃ Kind16 × Pos w × Digit w :=
  (Equiv.ofBijective _ (AddressDigits.tape_bijective _)).trans (lottery w)

theorem coinTape_bits (x : Fin (2^(4 + 9*Address.level w.m))) :
    coinTape w (fun i => Flat.bits x.val i.val) = lottery w x :=
  congrArg (lottery w) (Fin.ext (number_bits _ _ x.isLt))

theorem coinTape_eq (t : Bits (4 + 9*Address.level w.m)) :
    coinTape w t = lottery w (Flat.bitsEquiv _ t) := by
  have e : (fun i : Fin (4 + 9*Address.level w.m) =>
    Flat.bits (Flat.bitsEquiv _ t).val i.val) = t := funext (Flat.bitsEquiv_apply t)
  exact (congrArg (coinTape w) e).symm.trans (coinTape_bits w _)

end PZK.Input.Index

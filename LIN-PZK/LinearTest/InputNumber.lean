import LinearTest.BinaryHardwire
import Mathlib.Data.Nat.Log

/-!
# The external modulus for a hardwired program (P §6 and Appendix F)

For a positive program number E the external address length is the bit
length of E, including its marker. The modulus needs one more binary
digit than E. The internal arithmetic period does not enter this choice.
-/
namespace LinearTest.Reduction
open Nat.Partrec

/-- The least power of two strictly above a positive input. -/
def externalModulus (e : ℕ) : ℕ := 2 ^ (e.log2 + 1)

theorem externalModulus_pr : Primrec externalModulus :=
  Flat.powTwo_pr.comp (Primrec.succ.comp log2_pr)

@[simp] theorem external_log2 (e : ℕ) : (externalModulus e).log2 = e.log2 + 1 :=
  Nat.log2_two_pow

theorem external_gt (e : ℕ) : e < externalModulus e := Nat.lt_log2_self

theorem external_gt_one (e : ℕ) : 1 < externalModulus e :=
  Nat.one_lt_two_pow (by omega)

theorem external_least {e : ℕ} (he : 0 < e) (k : ℕ) :
    externalModulus e ≤ 2 ^ k ↔ e < 2 ^ k := by
  rw [externalModulus, Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))]
  exact Nat.log2_lt he.ne'

theorem external_clog {e : ℕ} (he : 0 < e) :
    e.log2 + 1 = Nat.clog 2 (e + 1) := by
  apply le_antisymm
  · exact (Nat.log2_lt he.ne').mpr (Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) (e + 1))
  · exact (Nat.le_pow_iff_clog_le (by decide : 1 < (2 : ℕ))).mp (external_gt e)

theorem external_formula {e : ℕ} (he : 0 < e) :
    externalModulus e = 2 ^ Nat.clog 2 (e + 1) := by
  rw [externalModulus, external_clog he]

theorem external_le_twice {e : ℕ} (he : 0 < e) : externalModulus e ≤ 2 * e := by
  rw [externalModulus, pow_succ']
  exact Nat.mul_le_mul_left 2 (Nat.log2_self_le he.ne')

theorem program_marker (c : Code) :
    (programNumber c).testBit ((externalModulus (programNumber c)).log2 - 1) = true := by
  rw [external_log2, Nat.add_sub_cancel, programNumber, payload_log2, payload_marker]

/-- Every external address is sampled exactly once by the indicated bits. -/
noncomputable def addressEquiv (e : ℕ) :
    (Fin (externalModulus e).log2 → Bool) ≃ Fin (externalModulus e) :=
  (Flat.bitsEquiv _).trans (finCongr (by rw [external_log2]; rfl))

theorem address_digit (e : ℕ) (a : Fin (externalModulus e).log2 → Bool)
    (i : Fin (externalModulus e).log2) :
    (addressEquiv e a).val.testBit i.val = a i := Flat.bitsEquiv_apply a i

/-- One prefix reduction and one computable external modulus for each
input. The bound on the number of fair address bits is uniform in the
input and independent of the chosen halting prefix endpoint. -/
theorem input_numbers {L : List Bool → Prop} (h : REPred L) :
    ∃ (e M : List Bool → ℕ) (K : ℕ), Primrec e ∧ Primrec M ∧
      (∀ x, 0 < e x ∧ M x = 2 ^ ((e x).log2 + 1) ∧ M x = 2 ^ Nat.clog 2 (e x + 1) ∧
        1 < M x ∧ e x < M x ∧ M x ≤ 2 * e x ∧ (∀ k : ℕ, M x ≤ 2 ^ k ↔ e x < 2 ^ k) ∧
        (M x).log2 ≤ K + 60 * x.length ∧ (e x).testBit ((M x).log2 - 1) = true) ∧
      ∀ x m, PrefixHalts (decodeProgram (e x)) m ↔ L x := by
  obtain ⟨c, _, hc, _, _, he⟩ := binary_hardwire h
  let e := fun x => programNumber (compactCode c x)
  have hp : Primrec e := programNumber_pr.comp hc
  refine ⟨e, fun x => externalModulus (e x), 3 * sizeOf c + 13, hp,
    externalModulus_pr.comp hp, ?_, ?_⟩
  · intro x
    have hx : 0 < e x := programNumber_pos _
    refine ⟨hx, rfl, external_formula hx, external_gt_one _, external_gt _, external_le_twice hx,
      external_least hx, ?_, program_marker _⟩
    rw [external_log2]
    unfold e
    have := programNumber_compact c x
    omega
  · intro x m
    rw [show e x = programNumber (compactCode c x) from rfl, decode_programNumber, he]

end LinearTest.Reduction

import CarryWire
import InputDecode

/-!
# From local fits to simultaneous correctness of the exposed digits

Only the first position digit is needed to obtain the uniform fit estimate.
The eight position and nine symbol marginal bounds are combined over
the original positions, without a product-law assumption for those digits.
-/

noncomputable section
namespace PZK.Carry
open LinearTest.Probe Finset PZK.AddressDigits
open scoped BigOperators Classical

variable {L M : ℕ} [NeZero L] [NeZero M] {ξ : ℝ}

def decoded (ξ : ℝ) (Z : ZMod L → ZMod M → ℝ) (a : ZMod L) : ℝ := (read ξ (Z a) : ℝ)

variable (Z : ZMod L → ZMod M → ℝ) (U R : ZMod M → ℝ) (d D : ℝ)
variable (s : Fin (L^8) → ℕ) (P : Fin (L^8) → Prop)

omit [NeZero L] in
theorem fit_from_positions (c : Fin (L^8) → ZMod L)
    (hp : (𝔼 j, miss (P j)) ≤ 1 / 10000)
    (hf : ∀ j, P j → Fit ξ (Z (c j)) (decoded ξ Z (c j))) :
    fitError ξ Z (decoded ξ Z) c ≤ 1 / 10000 := by
  apply le_trans _ hp
  apply Finset.expect_le_expect
  intro j _
  by_cases h : P j
  · simp [miss,h,hf j h]
  · rw [miss,miss,if_neg h]
    split <;> norm_num

/-- An explicit finite probability estimate for the last step of §3.4.
The true radix is recovered, and strictly more than half the positions
have a valid certificate and simultaneous correct digit values. -/
theorem many_good (hU : Fit ξ U d) (hR : Fit ξ R D)
    (hξ : 0 < ξ) (hsmall : q ξ ≤ 1 / 10^6)
    (hp : (𝔼 j, miss (P j)) ≤ 1 / 10000)
    (hpos : ∀ j, P j → ∀ i, Fit ξ (Z (digit j i)) (decoded ξ Z (digit j i)))
    (hsym : ∀ j, P j → ∀ i,
      Fit ξ (Z (symbolDigit (s j) i)) (decoded ξ Z (symbolDigit (s j) i)))
    (ha : addProbeError Z R id ≤ ξ / 10000)
    (hb : ∀ i, addProbeError Z R (fun j => symbolDigit (s j) i) ≤ ξ / 10000)
    (hi : incProbeError Z U R ≤ ξ / 10000) :
    D = L * d ∧
      (univ.filter (fun j => P j ∧
        (∀ i, decoded ξ Z (digit j i) = d * (digit j i).val) ∧
        (∀ i, decoded ξ Z (symbolDigit (s j) i) = d * (symbolDigit (L:=L) (s j) i).val))).card
        > L^8 / 2 := by
  have hu : fitError ξ Z (decoded ξ Z) id ≤ 1 / 10000 := by
    have h := fit_from_positions Z P (fun j => digit j 0) hp (fun j hj => hpos j hj 0)
    unfold fitError at h
    rw [uniform 0 (fun a => miss (Fit ξ (Z a) (decoded ξ Z a)))] at h
    exact h
  have hall (i : Fin 9) := from_probes Z U R (decoded ξ Z) d D
    (fun j => symbolDigit (s j) i) hU hR hξ hsmall hu
    (fit_from_positions Z P _ hp (fun j hj => hsym j hj i)) ha (hb i) hi
  exact ⟨(hall 0).1, Input.many s P _ d (hp.trans (by norm_num))
    (hall 0).2.1 (fun i => (hall i).2.2)⟩

end PZK.Carry

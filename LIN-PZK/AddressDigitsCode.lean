import CarryThreshold
import CarryHonest
import InputDecode
import MessageCode

/-!
## Binding the manuscript's binary-field code after digit recovery

The scaled position and symbol digits may come from the same table. A local
certificate at position j initially specifies some position a. Reconstructing
the first eight digits forces a = j. Reconstructing the remaining eight
therefore gives agreement of the two codewords at j.
-/
noncomputable section
namespace PZK.AddressDigits
open Finset PZK.Carry PZK.Message
open scoped BigOperators Classical
variable {L : ℕ} [NeZero L]

def scaled (z : ZMod L → ℝ) (j : Fin (L^8)) : ℝ :=
  ∑ i, z (digit j i) * (L : ℝ)^i.val

theorem scaled_correct (z : ZMod L → ℝ) (d : ℝ) (j : Fin (L^8))
    (good : ∀ i, z (digit j i) = d * (digit j i).val) :
    scaled z j = d * j.val := by
  simp only [scaled,good,mul_assoc,← Finset.mul_sum,reconstructReal]

variable (hL : ∃ k : ℕ, 0 < k ∧ L = 2^k)

/-- The position witness and its corresponding symbol witness in a decoded
certificate, with the common scale and radix already recovered. -/
def certificate (Y E : ℕ) (z : ZMod L → ℝ) (d : ℝ) (j : Fin (L^8)) : Prop :=
  ∃ a : Fin (L^8), scaled z j = d * a.val ∧
    scaled z (code L hL E j) = d * (code L hL Y a).val

theorem certificate_agreement {Y E : ℕ} {z : ZMod L → ℝ} {d : ℝ} (hd : d ≠ 0)
    (j : Fin (L^8)) (hc : certificate hL Y E z d j)
    (hp : ∀ i, z (digit j i) = d * (digit j i).val)
    (hs : ∀ i, z (digit (code L hL E j) i) = d * (digit (code L hL E j) i).val) :
    code L hL Y j = code L hL E j := by
  obtain ⟨a,ha,hb⟩ := hc
  rw [scaled_correct z d j hp] at ha
  have he : j = a := Fin.ext (Nat.cast_injective (mul_left_cancel₀ hd ha))
  subst a
  rw [scaled_correct z d _ hs] at hb
  exact Fin.ext (Nat.cast_injective (mul_left_cancel₀ hd hb.symm))

theorem binary_binding {Y E : ℕ} (hY : Y < (L^8)^(L^8/2)) (hE : E < (L^8)^(L^8/2))
    (z : ZMod L → ℝ) (d : ℝ) (hd : d ≠ 0)
    (hc : (𝔼 j, miss (certificate hL Y E z d j)) ≤ 1 / 1000)
    (hu : digitError z d id ≤ 1 / 1000)
    (hs : ∀ i : Fin 8, digitError z d (fun j => digit (code L hL E j) i) ≤ 1 / 1000) :
    Y = E := by
  have h := PZK.Input.many_digits (m := 8) (by decide)
    (fun j => digit (code L hL E j)) (certificate hL Y E z d) z d hc hu hs
  refine bind_on L hL hY hE _ h.le ?_
  intro j hj
  obtain ⟨_,hcj,hpj,hsj⟩ := mem_filter.mp hj
  exact certificate_agreement hL hd j hcj hpj hsj


/-- Honest digits give a certificate at each position, with no decoding error. -/
theorem honest_certificate (E : ℕ) (d : ℝ) (j : Fin (L^8)) :
    certificate hL E E (values d) d j :=
  ⟨j,scaled_correct _ _ _ (fun _ => rfl),scaled_correct _ _ _ (fun _ => rfl)⟩

/-- Quantitative binding using the two carry comparisons directly. The local
certificate bound is needed only after identifying the decoded radix with L.
There is no uniformity assumption on the eight output-digit distributions. -/
theorem binary_from_tests {M : ℕ} [NeZero M] {Y E radixValue : ℕ}
    (hY : Y < (radixValue^8)^(radixValue^8/2)) (hE : E < (L^8)^(L^8/2))
    (Z : ZMod L → ZMod M → ℝ) (U R : ZMod M → ℝ)
    (z : ZMod L → ℝ) (d : ℝ) (hd : d ≠ 0)
    (hU : Fit threshold U d) (hR : Fit threshold R (radixValue * d))
    (hf : fitError threshold Z z id ≤ 1 / 10000)
    (hs : ∀ i : Fin 8, fitError threshold Z z (fun j => digit (code L hL E j) i) ≤ 1 / 10000)
    (ha : addProbeError Z R id ≤ threshold / 10000)
    (hb : ∀ i : Fin 8, addProbeError Z R (fun j => digit (code L hL E j) i) ≤ threshold / 10000)
    (hi : incProbeError Z U R ≤ threshold / 10000)
    (hc : radixValue = L → (𝔼 j, miss (certificate hL Y E z d j)) ≤ 1 / 1000) :
    radixValue = L ∧ Y = E := by
  have tested (i : Fin 8) := from_probes Z U R z d (radixValue*d)
    (fun j => digit (code L hL E j) i) hU hR threshold_pos threshold_small hf (hs i) ha (hb i) hi
  have he : radixValue = L := Nat.cast_injective (mul_right_cancel₀ hd (tested 0).1)
  rw [he] at hY
  exact ⟨he,binary_binding hL hY hE z d hd (hc he) (tested 0).2.1 (fun i => (tested i).2.2)⟩

end PZK.AddressDigits

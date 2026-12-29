import DummyFamily
import LinearTest.RepairResult
import Recovery.HonRange
import Recovery.HonEquations
import Recovery.THon
import Advance.OuterJoint
import Advance.ControlGround

/-!
# Simultaneous choices of the structural tests

The full table-bit alphabet is fixed before choosing the prime. The
repair threshold uses its actual exponent. The finite Kazhdan cover
supplies equations on these same letters. Installing these equations
leaves all chart tests in place.
-/

noncomputable section
namespace PZK.Input.Index.Dummy
open LinearTest LinearTest.Table8 LinearTest.Hon.Generate LinearTest.Internal
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 120000
set_option Elab.async false
local instance : Fintype template.Token := template.finite_token

theorem constants (b : ℕ) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (δ η : ℝ)
      (R : Hon.Relators 8 J (H 8 p J)) (C : Hon.Lift.Laws (directionMap 8 p J))
      (Z : Finset (Hon.Equation (Symbols 8 p J))),
      (2 : ZMod p) ≠ 0 ∧
      Repair.Flags.Sufficient (exponent 8 J) p δ η ∧
      phiC 8 p J ⊆ C ∧
      RelativeT.Property (Presented (Hon.equations Z)) ⊤ ∧
      Center.groundList layout ⊆ R.chart ∧ b ≤ p := by
  obtain ⟨δ,η,N,hN⟩ := Repair.Flags.threshold (exponent 8 J)
  obtain ⟨p,hp,hp'⟩ := Nat.exists_infinite_primes (max N b)
  letI : Fact p.Prime := ⟨hp'⟩
  have hs := hN p ((le_max_left _ _).trans hp)
  have h2 : (2 : ZMod p) ≠ 0 := by
    have h : 12 < p := hs.2.2.2.2.1
    intro he
    have hd := (ZMod.natCast_zmod_eq_zero_iff_dvd 2 p).mp (by simpa using he)
    exact (not_le.mpr (show 2 < p from Nat.lt_trans (by decide) h)) (Nat.le_of_dvd (by decide) hd)
  let R : Hon.Relators 8 J (H 8 p J) := ⟨∅,∅⟩
  let C := fixedC 8 p J
  obtain ⟨Z,hz⟩ := Recovery.finite_tag (Symbols 8 p J)
  exact ⟨p,inferInstance,δ,η,Center.addGround layout R,C,Z,h2,hs,fixedC_phi 8 p J,hz,
    Center.hasGround layout R,(le_max_right _ _).trans hp⟩

theorem all_installed {p : ℕ} [Fact p.Prime]
      (R : Hon.Relators 8 J (H 8 p J)) (C : Hon.Lift.Laws (directionMap 8 p J))
      (Z : Finset (Hon.Equation (Symbols 8 p J))) :
      ∀ z ∈ Z, (concrete 0 p shapes (Hon.install Z R) C).Has (.raw (Hon.encodeEq z)) := by
  intro x hx
  obtain ⟨j,hj⟩ := Hon.install_has Z R 0 x hx
  exact ⟨.inl (.inl (.inr j)),hj⟩

end PZK.Input.Index.Dummy

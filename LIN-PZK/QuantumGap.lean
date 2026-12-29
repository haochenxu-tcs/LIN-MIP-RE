import DummyBlock
import DummyJoint
import DummyExternal
import DummyConstants
import DummyHalt
import DummyColors

/-!
# Uniform entangled soundness for the indexed arithmetic games

The same prime, relation lists, word lengths, and positive gap work
for all input instances. The strategy sequence has no restrictions
on the growth of the local dimensions.
-/
noncomputable section
namespace PZK.Input.Index.Dummy
open LinearTest LinearTest.Hon.Generate LinearTest.Internal LinearTest.Table8
  LinearTest.Game Filter
open scoped Classical Topology
local instance : Fintype template.Token := template.finite_token
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 300000
set_option Elab.async false
attribute [local irreducible] Hon.System.time Hon.System.span concrete directionMap

variable {p : ℕ} [Fact p.Prime] (R : Hon.Relators 8 J (H 8 p J))
  (C : Hon.Lift.Laws (directionMap 8 p J))
  (Z : Finset (Hon.Equation (Symbols 8 p J))) {δ η : ℝ}

theorem via_joint (w : ℕ → Instance)
    (h₂ : (2 : ZMod p) ≠ 0) (hi : Center.groundList layout ⊆ R.chart)
    (hphi : phiC 8 p J ⊆ C) (hp : Repair.Flags.Sufficient (exponent 8 J) p δ η)
    (h : Joint (concrete 0 p shapes R C) w p) : ∃ i, Halt (w i).E := by
  obtain ⟨Q,S,d,hs,hf,he⟩ := h
  exact of_readout w R C (ℓ:=0) (Q:=Q) (S:=S) (d:=d) hs h₂ hi hphi hp
    (colors shapes R C w S h₂ hf) he

theorem via_residuals (w : ℕ → Instance)
    (hz : RelativeT.Property (Presented (Hon.equations Z)) ⊤)
    (ht : ∀ z ∈ Z, (concrete 0 p shapes R C).Has (.raw (Hon.encodeEq z)))
    (V : ∀ i, Data (H 8 p J) p (w i))
    (h : (block p R C).suite.Residuals p w V) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Joint (concrete 0 p shapes R C) (w ∘ φ) p := by
  have hs := concrete_split (k:=0) shapes R C
  exact joint_limit (concrete 0 p shapes R C) w hs
    (installed _ p w Z ht hz) (transport_of_split _ p w hs)
    V h.loss h.period h.signal

theorem soundness
    (h₂ : (2 : ZMod p) ≠ 0) (hi : Center.groundList layout ⊆ R.chart)
    (hphi : phiC 8 p J ⊆ C) (hp : Repair.Flags.Sufficient (exponent 8 J) p δ η)
    (hz : RelativeT.Property (Presented (Hon.equations Z)) ⊤)
    (ht : ∀ z ∈ Z, (concrete 0 p shapes R C).Has (.raw (Hon.encodeEq z))) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∀ w, ¬Halt w.E → value ((block p R C).suite.parity p w) ≤ s := by
  apply (LinearTest.Reduction.uniform_gap_iff ((block p R C).suite.parity p)
    (fun w => Halt w.E)).mpr
  rintro ⟨w,T,hn,hT⟩
  obtain ⟨V,h⟩ := (block p R C).suite.matrices p w T hT
  obtain ⟨φ,_,hj⟩ := via_residuals R C Z w hz ht V h
  obtain ⟨i,hi'⟩ := via_joint R C (w ∘ φ) h₂ hi hphi hp hj
  exact hn (φ i) hi'

/-- All parameters, including soundness, precede the halting instance. -/
theorem quantum_gap :
    ∃ (p : ℕ) (_ : Fact p.Prime) (R : Hon.Relators 8 J (H 8 p J))
      (C : Hon.Lift.Laws (directionMap 8 p J)) (s : ℝ),
      0 < s ∧ s < 1 ∧
      (∀ w, Halt w.E → attained ((block p R C).suite.parity p w)) ∧
      (∀ w, ¬Halt w.E → value ((block p R C).suite.parity p w) ≤ s) := by
  obtain ⟨p,ip,δ,η,R,C,Z,h2,hp,hphi,hz,hi,_⟩ := constants 0
  obtain ⟨s,h₀,h₁,hno⟩ := soundness (Hon.install Z R) C Z h2 hi hphi hp hz
    (all_installed R C Z)
  exact ⟨p,ip,Hon.install Z R,C,s,h₀,h₁,perfect p (Hon.install Z R) C h2,hno⟩

end PZK.Input.Index.Dummy

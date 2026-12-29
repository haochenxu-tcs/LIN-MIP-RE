import QuantumGap

/-!
# The fixed indexed compiler and the absolute gap

Parameters for the finite relator tables are chosen once. An instance
can then be computed by the linear input transducer for an arbitrary
finite program. The proofs of the spectral facts in the parameter
record are never operands of the computation.
-/
noncomputable section
namespace PZK.Input.Index
open LinearTest LinearTest.Hon.Generate LinearTest.Internal LinearTest.Table8
  LinearTest.Game Filter Nat.Partrec Transducer Dummy
open scoped Classical Topology
local instance : Fintype template.Token := template.finite_token
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 550000
set_option Elab.async false
attribute [local irreducible] Hon.System.time Hon.System.span concrete directionMap

structure Parameters where
  p : ℕ
  [prime : Fact p.Prime]
  R : Hon.Relators 8 J (H 8 p J)
  C : Hon.Lift.Laws (directionMap 8 p J)
  Z : Finset (Hon.Equation (Symbols 8 p J))
  odd : (2 : ZMod p) ≠ 0
  sufficient : ∃ δ η, Repair.Flags.Sufficient (exponent 8 J) p δ η
  panels : phiC 8 p J ⊆ C
  kaz : RelativeT.Property (Presented (Hon.equations Z)) ⊤
  charts : Center.groundList layout ⊆ R.chart

namespace Parameters
attribute [instance] prime

theorem exists_params : Nonempty Parameters := by
  obtain ⟨p,ip,δ,η,R,C,Z,h2,hp,hphi,hz,hi,_⟩ := constants 0
  exact ⟨⟨p,R,C,Z,h2,⟨δ,η,hp⟩,hphi,hz,hi⟩⟩

variable (P : Parameters)

abbrev alphabet := Hon.Aux 8 J (H 8 P.p J)
abbrev system := concrete 0 P.p shapes (Hon.install P.Z P.R) P.C
abbrev fixed := block P.p (Hon.install P.Z P.R) P.C
def source (u : Instance) := P.fixed.suite.parity P.p u

theorem yes (u : Instance) (h : Halt u.E) : attained (P.source u) :=
  Dummy.perfect P.p _ P.C P.odd u h

theorem gap : ∃ s : ℝ, 0 < s ∧ s < 1 ∧
    ∀ u : Instance, ¬Halt u.E → value (P.source u) ≤ s := by
  obtain ⟨δ,η,hη⟩ := P.sufficient
  exact Dummy.soundness (Hon.install P.Z P.R) P.C P.Z P.odd P.charts P.panels hη
    P.kaz (all_installed P.R P.C P.Z)

def family (c : Code) : Family := fun x => P.source (instanceOfCode c x)

theorem four (c : Code) (x : Word) : ArityFour (P.family c x) :=
  P.fixed.suite.four P.p c x

theorem short (c : Code) : ShortTape (P.family c) :=
  P.fixed.suite.short P.p c

end Parameters

def acceptsCode (c : Code) : Language := fun x => Halt (instanceOfCode c x).E

theorem enumerable_code (c : Code) : REPred (acceptsCode c) :=
  (Nat.Partrec.Code.eval_part.comp (LinearTest.Reduction.decodeProgram_pr.to_comp.comp (program_pr c).to_comp)
    (Computable.const 0)).dom_re

theorem languages : Set.range acceptsCode = RE := by
  ext L
  constructor
  · rintro ⟨c,rfl⟩
    exact enumerable_code c
  · intro h
    obtain ⟨c,hc⟩ := exists_code (A:=L) h
    exact ⟨c,funext fun x => propext (hc x).symm⟩

/-- A useful interface for any implementation that preserves the sampled
rows up to a coherent change of identifiers. -/
structure Source (P : Parameters) (c : Code) where
  family : Family
  same : ∀ x, SameDraw (family x) (P.family c x) PUnit PUnit
  width : ∀ x, ArityFour (family x)
  length : ∀ x, (family x).tape = (P.family c x).tape

namespace Source
variable {P : Parameters} {c : Code} (G : Source P c)

theorem short : ShortTape G.family := by
  obtain ⟨D,hD⟩ := P.short c
  exact ⟨D,fun x hx => by rw [G.length]; exact hD x hx⟩

end Source
end PZK.Input.Index

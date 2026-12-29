import Advance.CanonFamily

/-! # The exact same sampler for the concrete machine family.
The relator sets, arithmetic template and scanner are fixed independently
of the input machine and of the verifier's random tape. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 100000
set_option Elab.async false
namespace LinearTest.Recovery
attribute [local irreducible] Hon.System.time Hon.System.span
open Hon.Generate
open scoped Classical

theorem book_scanner (W : Universal) (p : ℕ) [Fact p.Prime] {U : Type} [Fintype U]
    (A : Hon.System 8 (Table8.arity W.H) (Keys W) U) :
    ∃ q : Time.Clock.Verifier W.H A p, ∀ i, Time.Canonical i (Time.number i) →
      ∃ h : Time.Clock.ValidScanner q i,
        Nonempty (Canon.Models (Time.Clock.scanner q i h) ((A.presentation (book W) scale).verifier p i)) := by
  obtain ⟨q,hq⟩ := Time.Clock.scanner_models W.H A p
  refine ⟨q,fun i hi => ?_⟩
  rw [same_game W p A i]
  exact hq i hi

def HasScanner (G : ℕ → Game.LCS) : Prop :=
  ∃ (p : ℕ) (_ : Fact p.Prime) (t k L b : ℕ) (I : Type) (_ : Fintype I)
    (q : Time.Clock.Device p t k L b I), ∀ i, Time.Canonical i (Time.number i) →
      ∃ h : Time.Clock.ValidScanner q i,
        Nonempty (Canon.Models (Time.Clock.scanner q i h) (G i))

theorem installed_scanner (W : Universal) (p : ℕ) [Fact p.Prime] {U : Type} [Fintype U]
    (A : Hon.System 8 (Table8.arity W.H) (Keys W) U) :
    HasScanner ((A.presentation (book W) scale).verifier p) := by
  obtain ⟨q,hq⟩ := book_scanner W p A
  exact ⟨p,inferInstance,_,_,_,_,_,inferInstance,q,hq⟩

theorem system_scanner (W : Universal) (p : ℕ) [Fact p.Prime]
    {U : Type} [Fintype U] [AddCommGroup U] [Module (ZMod p) U]
    (D : U →ₗ[ZMod p] Hon.Lift.TwoRing 8 p (Keys W))
    (R : Hon.Relators 8 (Keys W) (Hon.Panel.Coeff p U)) (C : Hon.Lift.Laws D) :
    HasScanner (games W D R C) :=
  installed_scanner W p (sys W D R C)

theorem family_scanner (W : Universal) (p : ℕ) [Fact p.Prime]
    (R : Lists W p) (C : OuterLists W p) (Z : Relations W p) :
    HasScanner (family W p R C Z) :=
  system_scanner W p (Dir W p) (Hon.install Z R) (required 8 p (Keys W) ∪ C)

end LinearTest.Recovery

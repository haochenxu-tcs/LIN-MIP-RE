import Recovery.Select
import Recovery.Timing

/-! Joint statement for the fixed arithmetic polynomial. No premise
about the input language, the polynomial template or a property-(T)
group. The two remaining soundness premises are shown explicitly. -/
noncomputable section
namespace LinearTest.Recovery
attribute [local irreducible] Hon.System.time Hon.System.span
open Finset Filter Draw Draw.Plan Draw.Plan.Presentation ChartsRecovery Table8
open Hon.Generate
open scoped Classical BigOperators Topology
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 220000
set_option Elab.async false


theorem same_game (W : Universal) (p : ℕ) [Fact p.Prime]
    {U : Type} [Fintype U] (A : Hon.System 8 (arity W.H) (Keys W) U) (i : ℕ) :
    (A.presentation (book W) scale).verifier p i =
      (Time.Structural.presentation W.H A).verifier p i :=
  congrArg₂ (fun B s => (A.presentation B s).verifier p i)
    (show book W = Time.Structural.machines W.H from rfl)
    (show scale = Time.templateWidth from rfl)

theorem timed_book (W : Universal) (p : ℕ) [Fact p.Prime]
    {U : Type} [Fintype U] (A : Hon.System 8 (arity W.H) (Keys W) U)
    (G : ℕ → Game.LCS) (hg : G = (A.presentation (book W) scale).verifier p)
    (ha : ∀ i, Game.ArityFour (G i)) (hy : ∀ i, halts i → Game.attained (G i)) :
    Timed W A p G :=
  join_time W A p G (fun i => (congrFun hg i).trans (same_game W p A i)) ha hy

def Costed (W : Universal) (p : ℕ) [Fact p.Prime]
    {U : Type} [Fintype U] [AddCommGroup U] [Module (ZMod p) U]
    (D : U →ₗ[ZMod p] Hon.Lift.TwoRing 8 p (Keys W))
    (R : Hon.Relators 8 (Keys W) (Hon.Panel.Coeff p U)) (C : Hon.Lift.Laws D)
    (G : ℕ → Game.LCS) : Prop := Timed W (sys W D R C) p G

theorem timed_system (W : Universal) (p : ℕ) [Fact p.Prime]
    {U : Type} [Fintype U] [AddCommGroup U] [Module (ZMod p) U]
    (D : U →ₗ[ZMod p] Hon.Lift.TwoRing 8 p (Keys W))
    (R : Hon.Relators 8 (Keys W) (Hon.Panel.Coeff p U)) (C : Hon.Lift.Laws D)
    (h2 : (2 : ZMod p) ≠ 0) :
    Costed W p D R C (games W D R C) :=
  timed_book W p (sys W D R C) (games W D R C) rfl
    (four W D R C) (perfect W D R C h2)

theorem timed_family (W : Universal) (p : ℕ) [Fact p.Prime]
    (R : Lists W p) (C : OuterLists W p) (Z : Relations W p) (h2 : (2 : ZMod p) ≠ 0) :
    Costed W p (Dir W p) (Hon.install Z R) (Hon.Generate.required 8 p (Keys W) ∪ C) (family W p R C Z) :=
  timed_system W p (Dir W p) (Hon.install Z R) (Hon.Generate.required 8 p (Keys W) ∪ C) h2

/-- The selected presentation, actual score identity, attained perfect
strategy, and conditional uniform soundness concern one and the same
family. The prime can be taken as large as required by the chamber theorem. -/
theorem machine_family (p : ℕ) [Fact p.Prime] (h2 : (2 : ZMod p) ≠ 0) :
    let W := univPoly
    ∃ Z : Relations W p, RelativeT.Property (Internal.Presented (Hon.equations Z)) ⊤ ∧
      ∀ (R : Lists W p) (C : OuterLists W p),
        covered (checks W p R C Z) (Hon.equations Z) ∧
        (∀ i, Game.ArityFour (family W p R C Z i)) ∧
        (∀ i, halts i → Game.attained (family W p R C Z i)) ∧
        Costed W p (Dir W p) (Hon.install Z R) (Hon.Generate.required 8 p (Keys W) ∪ C) (family W p R C Z) ∧
        (FixedApproximate W p R C Z → Charts (checks W p R C Z) layout p →
          ∃ s : ℝ, 0 < s ∧ s < 1 ∧
            (∀ i, ¬ halts i → Game.value (family W p R C Z i) ≤ s) ∧
            Compiles (family W p R C Z) s) := by
  obtain ⟨Z,hz,h⟩ := select_tests univPoly p h2
  refine ⟨Z,hz,?_⟩
  intro R C
  obtain ⟨hc,har,hy,hr⟩ := h R C
  exact ⟨hc,har,hy,timed_family univPoly p R C Z h2,hr⟩

end LinearTest.Recovery

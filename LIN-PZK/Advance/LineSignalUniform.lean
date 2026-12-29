import Advance.LineSignal
import Advance.Packet
import Advance.LocalSurvey

/-! # One signal gap for every cell, including vanishingly small cells -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 550000
namespace LinearTest.Hon.FiniteImage
open Filter ExpanderMass Expand Equiv Decomp ChartsRecovery Atom
open Generate Draw Test Words BitGame Parity Finset
open scoped Classical Topology BigOperators
attribute [local irreducible] System.time System.span
variable {r k p : ℕ} [Fact p.Prime] {J O : Type} [Fintype J]
    (σ : J → Shape r) (P : Relators r J (H r p J)) (C : Lift.Laws (directionMap r p J))
    (B : Family r k O J)
    (S : ∀ i, ((concrete k p σ P C).pad B i).Points p)
    {h : ℝ} (T : Tower (phiMark r p J) h (fun i => Pt (S i).dim) atTop)
    {η : ℝ}

theorem signal_uniform (hs : Survey σ P C B S T η)
    (hc : 0 < distance r p J η) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ i in atTop, ∀ A : (T.S i).Cell,
      density {x : (T.S i).Space A | liftColor (S i).dim (S i).f x.val ≠ 0} < t ∨
      distance r p J η / 2 ≤ density {x : (T.S i).Space A |
        liftColor (S i).dim (S i).f x.val ≠ 0} := by
  apply cofinal_all
  intro f hf A
  obtain ⟨ε,M,q,D,_,_,_,_,F,E,g,he,hv,hd,hg,hr,_⟩ := hs.2.2.2.2.1 f hf A
  obtain ⟨n,hn⟩ := (D.signal_gap E hv hd F g hg hr hc ht).exists
  refine ⟨n+q,?_⟩
  simp only [he] at hn
  exact hn.imp And.left And.left

end LinearTest.Hon.FiniteImage

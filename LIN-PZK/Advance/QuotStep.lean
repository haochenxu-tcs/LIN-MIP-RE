import Advance.QuotWords
import Advance.QuotSource

/-! Approximate pair actions on every retained expanding component.
The extra pair and overlap relations are transported from readout tests,
not imposed as equations in the finite Kazhdan presentation. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 90000
namespace LinearTest.Hon.FiniteImage
open Draw Test Words BitGame ChartsRecovery Parity Filter Atom Panel Generate Equiv
open Expand Decomp ExpanderMass Pruning
open scoped Classical Topology
attribute [local irreducible] System.time

variable {r k p : ℕ} [Fact p.Prime] {J O : Type} [Fintype J]
    {l : Filter ℕ} {h : ℝ}

def onPair {X : ℕ → Type} [∀ i, Fintype (X i)]
    (T : Tower (phiMark r p J) h X l) (f : ℕ → ℕ) (A : ∀ n, (T.S (f n)).Cell)
    (i : Three) (n : ℕ) (x : groupAt r p J i) : Perm (Cell T f A n) :=
  onCell T f A n (liftPair i x)

variable (σ : J → Shape r) (P : Relators r J (H r p J)) (C : Lift.Laws (directionMap r p J))
    (B : Family r k O J) (ℓ : ℕ)
    {R : Plan.Presentation.MatrixData ((concrete k p σ P C).pad B) p}
    {S : ∀ i, ((concrete k p σ P C).pad B i).Points p} {d : ℕ → ℝ}
    (hs : ((concrete k p σ P C).presentation B ℓ).Readout R l S d)
    (hc : phiC r p J ⊆ C)
    {T : Tower (phiMark r p J) h (fun i => Pt (S i).dim) l}
    (hT : Accurate σ P C B S T) {f : ℕ → ℕ} (hf : Tendsto f atTop l)
    (A : ∀ n, (T.S (f n)).Cell)
include hT hf

theorem local_word (v : Index r p J) (g : PhiCover r p J)
    (e : Panel.Close l (sample σ P C B S v) (fun i => phiPerm σ P C B S i g)) :
    Compared A (sample σ P C B S v) (fun i => (T.S i).π g) := by
  have h₁ := compared (T:=T) (A:=A) (s:=sample σ P C B S v)
    (t:=sample σ P C B S (.inl g)) hf (hT.eqn v (.inl g) e)
  have h₂ := compared (T:=T) (A:=A) (s:=fun i => phiPerm σ P C B S i g)
    (t:=fun i => (T.S i).π g) hf (hT.coverEdit g)
  exact h₁.trans h₂

include hs hc in
theorem onPair_tracks (i : Three) (x : groupAt r p J i) :
    Tendsto (fun n => density {y : Cell T f A n |
      run (concrete k p σ P C) B S i (f n) x y.val ≠ (onPair (r:=r) (p:=p) (J:=J) T f A i n x y).val})
      atTop (𝓝 0) :=
  local_word σ P C B hT hf A (.inr (.inr (.inl ⟨i,x⟩))) (liftPair i x)
    (liftPair_close σ P C B ℓ hs hc i x).symm

end LinearTest.Hon.FiniteImage

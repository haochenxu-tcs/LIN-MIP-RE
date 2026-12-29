import Advance.OuterPerm
import Recovery.HonPairLimits

/-! The Hamming approximations of the fixed cover live on the sampler's
points. The same readout witnesses every word limit. No subsequence,
separation hypothesis, or finite presentation of Φ is required. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 340000

namespace LinearTest.Hon.Generate
open Test Words BitGame Lift Draw ChartsRecovery Parity Filter Atom Equiv
open scoped Classical Topology
attribute [local irreducible] System.time

variable {r k p : ℕ} [Fact p.Prime] {J O : Type} [Fintype J]
    (σ : J → Shape r) (P : Relators r J (H r p J))
    (C : Laws (directionMap r p J)) (B : Family r k O J) (ℓ : ℕ)
    {l : Filter ℕ} {R : Plan.Presentation.MatrixData ((concrete k p σ P C).pad B) p}
    {S : ∀ i, ((concrete k p σ P C).pad B i).Points p} {d : ℕ → ℝ}
    (hs : ((concrete k p σ P C).presentation B ℓ).Readout R l S d)

def onSymbols (S : ∀ i, ((concrete k p σ P C).pad B i).Points p)
    (i : ℕ) (a : Symbols r p J) : Perm (Pt (S i).dim) :=
  (concrete k p σ P C).letters B S i (Lift.spell a)

def onRoots (S : ∀ i, ((concrete k p σ P C).pad B i).Points p)
    (i : ℕ) (a : Source r p J) : Perm (Pt (S i).dim) :=
  onSymbols σ P C B S i (rootOf a)

def phiPerm (S : ∀ i, ((concrete k p σ P C).pad B i).Points p)
    (i : ℕ) (g : PhiCover r p J) : Perm (Pt (S i).dim) :=
  OuterKit.realize (X := fun n => Pt (S n).dim) (phiR r p J : Set (FreeGroup (Source r p J))) (onRoots σ P C B S) i g

theorem phiPerm_one (i : ℕ) : phiPerm σ P C B S i 1 = 1 :=
  OuterKit.realize_one (X := fun n => Pt (S n).dim) (phiR r p J : Set (FreeGroup (Source r p J))) (onRoots σ P C B S) i

include hs

theorem symbols_limit {w : W (Symbols r p J)}
    (hw : ∃ z ∈ required r p J ∪ C, z.val = w) :
    Tendsto (fun i => Hamming.d
      (word (orient (onSymbols σ P C B S i)) w) 1) l (𝓝 0) := by
  obtain ⟨z,hz,rfl⟩ := hw
  have h := Lift.mixed_limit (directionMap r p J) σ P (required r p J ∪ C)
    B ℓ hs ⟨z,hz⟩
  simp only [System.runWord,rename_eval] at h
  exact h

theorem installed_models {I : Type} (f : I → Symbols r p J)
    (F : Finset (FreeGroup I))
    (hF : ∀ x ∈ F, ∃ w ∈ C, w.val = rename f (OuterKit.syntaxOf x)) :
    OuterKit.Models (X := fun n => Pt (S n).dim) (F : Set (FreeGroup I)) (fun i z => onSymbols σ P C B S i (f z)) l := by
  intro x hx
  obtain ⟨z,hz,he⟩ := hF x hx
  have h := symbols_limit σ P C B ℓ hs ⟨z,Finset.mem_union_right _ hz,he⟩
  simp only [rename_eval,OuterKit.syntax_eval] at h
  exact h

variable (hc : phiC r p J ⊆ C)
include hc

theorem phiModels : OuterKit.Models (X := fun n => Pt (S n).dim) (phiR r p J : Set (FreeGroup (Source r p J))) (onRoots σ P C B S) l := by
  refine installed_models σ P C B ℓ hs rootOf (phiR r p J) ?_
  intro x hx
  obtain ⟨w,hw,he⟩ := phiInstalled r p J hx
  exact ⟨w,hc hw,he⟩

theorem phiEqual {a b : FreeGroup (Source r p J)}
    (he : PresentedGroup.mk (phiR r p J : Set (FreeGroup (Source r p J))) a = PresentedGroup.mk (phiR r p J : Set (FreeGroup (Source r p J))) b) :
    Tendsto (fun i => Hamming.d (FreeGroup.lift (onRoots σ P C B S i) a)
      (FreeGroup.lift (onRoots σ P C B S i) b)) l (𝓝 0) :=
  (phiModels σ P C B ℓ hs hc).equal he

theorem phiPerm_mul (g h : PhiCover r p J) :
    Tendsto (fun i => Hamming.d
      (phiPerm σ P C B S i g * phiPerm σ P C B S i h)
      (phiPerm σ P C B S i (g*h))) l (𝓝 0) :=
  (phiModels σ P C B ℓ hs hc).mul g h

theorem phiPerm_gen (a : Source r p J) :
    Tendsto (fun i => Hamming.d
      (phiPerm σ P C B S i (PresentedGroup.of a))
      ((concrete k p σ P C).letters B S i (Lift.spell (rootOf a)))) l (𝓝 0) :=
  (phiModels σ P C B ℓ hs hc).gen a

theorem phiPerm_word (w : W (Source r p J)) :
    Tendsto (fun i => Hamming.d
      (phiPerm σ P C B S i (PresentedGroup.mk (phiR r p J : Set (FreeGroup (Source r p J))) (FreeGroup.mk w)))
      (word (orient (onRoots σ P C B S i)) w)) l (𝓝 0) :=
  (phiModels σ P C B ℓ hs hc).word w

end LinearTest.Hon.Generate

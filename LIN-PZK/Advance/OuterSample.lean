import Advance.OuterConj
import Advance.OuterJoint

/-! Sampled limits of all words of the joint presentation. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 500000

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

def jointPerm (S : ∀ i, ((concrete k p σ P C).pad B i).Points p)
    (i : ℕ) (g : Joint r p J) : Perm (Pt (S i).dim) :=
  OuterKit.realize (X := fun n => Pt (S n).dim)
    (jointR r p J : Set (FreeGroup (Symbols r p J))) (onSymbols σ P C B S) i g

theorem jointPerm_one (i : ℕ) : jointPerm σ P C B S i 1 = 1 :=
  OuterKit.realize_one (X := fun n => Pt (S n).dim)
    (jointR r p J : Set (FreeGroup (Symbols r p J))) (onSymbols σ P C B S) i

include hs

theorem chartModels_of_list (hh : chartList r ⊆ P.chart) :
    OuterKit.Models (X := fun n => Pt (S n).dim)
      (chartR r : Set (FreeGroup (Controls r))) (onControls σ P C B S) l := by
  intro x hx
  obtain ⟨w,hw,he⟩ := chartInstalled r hx
  have h := Lift.chart_limit (directionMap r p J) σ P (required r p J ∪ C)
    B ℓ hs ⟨w,hh hw⟩
  simp only [System.runWord,he,rename_eval,id_eq,OuterKit.syntax_eval] at h
  exact h

variable (hc : fixedC r p J ⊆ C)
include hc

theorem chartModels :
    OuterKit.Models (X := fun n => Pt (S n).dim)
      (chartR r : Set (FreeGroup (Controls r))) (onControls σ P C B S) l := by
  intro x hx
  obtain ⟨w,hw,he⟩ := OuterKit.installed motion (group (directionMap r p J))
    (chartInto r p J) chartLabel chartLabel_eval (chartR r) (chartR_true r) hx
  have h := symbols_limit σ P C B ℓ hs
    ⟨w,Finset.mem_union_right _ (hc (Finset.mem_union_right _ (Finset.mem_union_left _ hw))),he⟩
  simp only [rename_eval,onSymbols_chart,OuterKit.syntax_eval] at h
  exact h

theorem jointModels :
    OuterKit.Models (X := fun n => Pt (S n).dim)
      (jointR r p J : Set (FreeGroup (Symbols r p J))) (onSymbols σ P C B S) l := by
  intro x hx
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hx
  simp only [Recovery.eval_word]
  refine symbols_limit σ P C B ℓ hs ⟨w,?_,rfl⟩
  exact Finset.union_subset_union (Finset.Subset.refl _) hc hw

theorem jointPerm_mul (a b : Joint r p J) :
    Tendsto (fun i => Hamming.d
      (jointPerm σ P C B S i a * jointPerm σ P C B S i b)
      (jointPerm σ P C B S i (a*b))) l (𝓝 0) :=
  (jointModels σ P C B ℓ hs hc).mul a b

theorem jointPerm_gen (a : Symbols r p J) :
    Tendsto (fun i => Hamming.d
      (jointPerm σ P C B S i (jointGen r p J a))
      ((concrete k p σ P C).letters B S i (Lift.spell a))) l (𝓝 0) :=
  (jointModels σ P C B ℓ hs hc).gen a

theorem jointPerm_word (w : W (Symbols r p J)) :
    Tendsto (fun i => Hamming.d
      (jointPerm σ P C B S i (PresentedGroup.mk (jointR r p J : Set (FreeGroup (Symbols r p J)))
        (FreeGroup.mk w))) (word (orient (onSymbols σ P C B S i)) w)) l (𝓝 0) :=
  (jointModels σ P C B ℓ hs hc).word w

end LinearTest.Hon.Generate

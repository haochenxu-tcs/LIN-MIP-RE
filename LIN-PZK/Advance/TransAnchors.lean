import Advance.ControlRelators
import Advance.PathChain

/-! # Fixed words identifying the actual external anchors
The selected generators are represented by their literal control letters.
All other integral matrices may be represented by signed words on these
same letters, independently of the period and of the readout. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 240000
namespace LinearTest.Hon.Generate
open Test Words BitGame Lift Draw ChartsRecovery Parity Filter Atom Equiv Expand Decomp OuterKit
open scoped Classical Topology
attribute [local irreducible] System.time

theorem anchor_expression (g : Gamma) :
    ∃ w : W AnchorSet, word (orient Subtype.val) w = g := by
  let π : FreeGroup AnchorSet →* Gamma := FreeGroup.lift Subtype.val
  have h : Subgroup.closure (Set.range choose) ≤ π.range := by
    apply (Subgroup.closure_le _).mpr
    intro x hx
    exact ⟨FreeGroup.of (⟨x,hx⟩ : AnchorSet),by simp only [π,FreeGroup.lift.of]⟩
  rw [choose_generates] at h
  obtain ⟨⟨w⟩,ha⟩ := h (Subgroup.mem_top g)
  exact ⟨w,by rw [← Recovery.eval_word]; exact ha⟩

def anchorExpr (g : Gamma) : W AnchorSet :=
  if hg : g ∈ Set.range choose then [(⟨g,hg⟩,true)] else (anchor_expression g).choose

theorem anchorExpr_eval (g : Gamma) : word (orient Subtype.val) (anchorExpr g) = g := by
  unfold anchorExpr
  split
  · simp only [word,orient,ite_true,mul_one]
  · exact (anchor_expression g).choose_spec

def anchorWords (r : ℕ) (g : Gamma) : W (Controls r) := rename Sum.inr (anchorExpr g)

theorem anchorWords_letter (r : ℕ) (g : Gamma) (hg : g ∈ Set.range choose) :
    anchorWords r g = [(.inr ⟨g,hg⟩,true)] := by
  rw [anchorWords,anchorExpr,dif_pos hg]
  rfl

theorem anchorWords_external (r : ℕ) (g : Gamma) : externalPart (anchorWords r g) = g := by
  rw [anchorWords,externalPart_external,anchorExpr_eval]

theorem anchorWords_ground (r : ℕ) (g : Gamma) : groundOnly (anchorWords r g) = [] :=
  groundOnly_external _

variable {r k p : ℕ} [Fact p.Prime] {J O : Type} [Fintype J]
    (σ : J → Shape r) (P : Relators r J (H r p J))
    (C : Laws (directionMap r p J)) (B : Family r k O J) (ℓ : ℕ)
    {l : Filter ℕ} {R : Plan.Presentation.MatrixData ((concrete k p σ P C).pad B) p}
    {S : ∀ i, ((concrete k p σ P C).pad B i).Points p} {d : ℕ → ℝ}
    (hs : ((concrete k p σ P C).presentation B ℓ).Readout R l S d)

include hs

theorem anchorWords_all (g : Gamma) :
    Tendsto (fun i => Hamming.d
      (Path.execute (onControls σ P C B S) (anchorWords r g) i)
      ((S i).external (reduction ((concrete k p σ P C).pad B i).m g))) l (𝓝 0) := by
  have h := sampled_split σ P C B ℓ hs (anchorWords r g)
  rw [anchorWords_external,anchorWords_ground,Recovery.eval_word,Recovery.eval_word] at h
  simp only [word,mul_one] at h
  rw [OuterKit.readWord] at h
  exact (project_eq _ _).mp h

theorem anchorWords_limit (g : Gamma) (hg : g ∈ Set.range choose) :
    Tendsto (fun i => Hamming.d
      (Path.execute (onControls σ P C B S) (anchorWords r g) i)
      ((S i).external (reduction ((concrete k p σ P C).pad B i).m g))) l (𝓝 0) := by
  rw [anchorWords_letter _ _ hg]
  simp only [Path.execute,word,orient,ite_true,mul_one]
  exact (project_eq _ _).mp (gamma_right σ P C B ℓ hs ⟨g,hg⟩)

end LinearTest.Hon.Generate

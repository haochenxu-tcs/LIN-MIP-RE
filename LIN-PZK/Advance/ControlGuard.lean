import Advance.ControlWords

/-! The bit guard is checked on every native stabilizer generator. It
does not assert commutation with arbitrary controls. Mixed relators
are available exactly when supplied in the sampled list. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 240000
namespace LinearTest.Hon.Generate
open Test Words BitGame Lift Draw ChartsRecovery Parity Filter Atom Equiv Expand Decomp
open scoped Classical Topology
attribute [local irreducible] System.time

variable {r k p : ℕ} [Fact p.Prime] {J O : Type} [Fintype J]
    (σ : J → Shape r) (P : Relators r J (H r p J))
    (C : Laws (directionMap r p J)) (B : Family r k O J) (ℓ : ℕ)
    {l : Filter ℕ} {R : Plan.Presentation.MatrixData ((concrete k p σ P C).pad B) p}
    {S : ∀ i, ((concrete k p σ P C).pad B i).Points p} {d : ℕ → ℝ}
    (hs : ((concrete k p σ P C).presentation B ℓ).Readout R l S d)

def bitCarry (p : ℕ) (j j' : J) (w : W (Controls r)) : W (Symbols r p J) :=
  rel (rename chartLabel w ++ single (bitLabel r p j))
    (single (bitLabel r p j') ++ rename chartLabel w)

include hs

theorem bitControl_comm (j : J) (g : Ground r) :
    Near l (fun i => word (orient (onControls σ P C B S i))
      (rename Sum.inl (guardWord (σ j) g)) * onBit σ P C B S i j)
        (fun i => onBit σ P C B S i j * word (orient (onControls σ P C B S i))
          (rename Sum.inl (guardWord (σ j) g))) := by
  have h := Lift.guard_limit (directionMap r p J) σ P (required r p J ∪ C) B ℓ hs j g
  simp only [System.runWord,rename_eval] at h
  simp only [Near,rename_eval]
  exact h

theorem bitControl_rel (j j' : J) (w : W (Controls r)) (h : ∃ a ∈ C, a.val = bitCarry p j j' w) :
    Near l (fun i => word (orient (onControls σ P C B S i)) w * onBit σ P C B S i j)
      (fun i => onBit σ P C B S i j' * word (orient (onControls σ P C B S i)) w) := by
  obtain ⟨a,ha,he⟩ := h
  have ht := symbols_limit σ P C B ℓ hs ⟨a,Finset.mem_union_right _ ha,he⟩
  simp only [bitCarry,rel,MarkerWord.append,inv_eval,System.hamming_cancel,eval_single,
    rename_eval,onSymbols_chart] at ht
  exact ht

end LinearTest.Hon.Generate

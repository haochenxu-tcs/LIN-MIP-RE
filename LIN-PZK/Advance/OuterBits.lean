import Advance.OuterConj

/-! Hamming limits of the chosen bit words on the same root alphabet. -/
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

def onBit (S : ∀ i, ((concrete k p σ P C).pad B i).Points p)
    (i : ℕ) (j : J) : Perm (Pt (S i).dim) :=
  onSymbols σ P C B S i (bitLabel r p j)

include hs

theorem bit_mul (j : J) :
    Tendsto (fun i => Hamming.d
      (onBit σ P C B S i j * onBit σ P C B S i j) 1) l (𝓝 0) := by
  have h := (concrete k p σ P C).word_limit B ℓ hs
    (w:=single (bitName j) ++ single (bitName j))
    ⟨.inl (.inl (.inl (.inr (.inl (.inl j))))),rfl⟩
  simp only [MarkerWord.append,eval_single] at h
  exact h

theorem bit_comm (j : J) (z : Source r p J) :
    Tendsto (fun i => Hamming.d
      (onBit σ P C B S i j * onRoots σ P C B S i z)
      (onRoots σ P C B S i z * onBit σ P C B S i j)) l (𝓝 0) := by
  have h := fixed_rel σ P C B ℓ hs
    (u := single (bitLabel r p j) ++ single (rootOf z))
    (v := single (rootOf z) ++ single (bitLabel r p j))
    (.inr (.inl (j,z.1,z.2,z.2 none))) rfl
  simp only [MarkerWord.append,eval_single] at h
  exact h

theorem bit_word (j : J) :
    Tendsto (fun i => Hamming.d
      (onBit σ P C B S i j)
      (word (orient (onRoots σ P C B S i)) (bit_expression r p j).choose)) l (𝓝 0) := by
  have h := fixed_rel σ P C B ℓ hs (u:=single (bitLabel r p j))
    (v:=rename rootOf (bit_expression r p j).choose) (.inl j) rfl
  refine h.congr' (Eventually.of_forall fun i => ?_)
  rw [eval_single,rename_eval]
  rfl

end LinearTest.Hon.Generate

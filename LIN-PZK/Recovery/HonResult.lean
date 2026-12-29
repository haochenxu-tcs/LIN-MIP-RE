import Recovery.HonRange
import Recovery.HonAlong

/-! # The three actual finite groups and all common panel words
The alphabet size bound is chosen before the prime and the instance.
Every wide coefficient in the readout is identified with its unique
representative from the chosen linear section.
-/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 350000
namespace LinearTest.Hon.Generate
open Draw Test Words BitGame ChartsRecovery Parity Filter Atom Panel
open scoped Classical Topology
attribute [local irreducible] System.time

variable {r k p : ℕ} [Fact p.Prime] {O J : Type} [Fintype J]
    (σ : J → Shape r) (P : Relators r J (H r p J)) (C : Lift.Laws (directionMap r p J))
    (B : Family r k O J) (ℓ : ℕ) {l : Filter ℕ}
    {R : Plan.Presentation.MatrixData ((concrete k p σ P C).pad B) p}
    {S : ∀ i, ((concrete k p σ P C).pad B i).Points p} {d : ℕ → ℝ}
    (hs : ((concrete k p σ P C).presentation B ℓ).Readout R l S d)
include hs

theorem normalized_limit (a : Three) (x : H r p J) :
    let A := concrete k p σ P C
    Panel.Close l (rootSeq A B S a x) (rootSeq A B S a (normalized a x)) := by
  have ht := (concrete k p σ P C).relation_limit B ℓ hs (normalized_checked σ P C a x)
  simp only [System.runWord,eval_single] at ht
  exact ht

theorem local_groups :
    let A := concrete k p σ P C
    let ι := sectionMap r p J
    (1 ≤ exponent r J ∧ p ≤ Fintype.card (Wide r p J) ∧
      Fintype.card (Wide r p J) ≤ p ^ exponent r J) ∧
    (∀ a x, Panel.Close l (rootSeq A B S a x) (rootSeq A B S a (normalized a x))) ∧
    Shared A B S ι l ∧
    acts (X:=fun i => Pt (S i).dim) l
      (fun i x => A.runWord B S i (wordAt 0 (Pair.first ι x))) ∧
    acts (X:=fun i => Pt (S i).dim) l
      (fun i x => A.runWord B S i (wordAt 2 (Pair.second ι x))) ∧
    acts (X:=fun i => Pt (S i).dim) l
      (fun i x => A.runWord B S i (wordAt 1 (Pair.third x))) :=
  ⟨degree r p J, normalized_limit σ P C B ℓ hs,
    full_shared B ℓ (sectionMap r p J) (directionMap r p J) σ P (required r p J ∪ C) hs,
    three_actions _ B ℓ (full_tables (directionMap r p J) σ P (required r p J ∪ C)) hs
      (sectionMap r p J)⟩

theorem conjugation_limit (a : Controls r) (s : Bool) (t : Three) (x : H r p J) :
    let A := concrete k p σ P C
    Tendsto (fun i => Hamming.d (A.runWord B S i
      (rename Lift.spell (check (.inr (.inr (a,s,t,x)))))) 1) l (𝓝 0) :=
  (concrete k p σ P C).word_limit B ℓ hs (concrete_word σ P C (.inr (.inr (a,s,t,x))))

end LinearTest.Hon.Generate

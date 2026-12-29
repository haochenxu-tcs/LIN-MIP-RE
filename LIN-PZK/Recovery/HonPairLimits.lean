import Recovery.HonRelations

/-! # The sampled relation and field errors of each pair
The six letters in a pair name are the same root names that occur in
the field tests. All three adjacent pairs use one sequence of points.
-/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 360000
namespace LinearTest.Hon.Lift
open Draw Test Words BitGame ChartsRecovery Parity Filter Atom Panel
open scoped Classical Topology
attribute [local irreducible] System.time

variable {r k p : ℕ} [Fact p.Prime] {O J U : Type} [Fintype J] [Fintype U]
    [AddCommGroup U] [Module (ZMod p) U] (D : U →ₗ[ZMod p] TwoRing r p J)
    (σ : J → Shape r) (P : Relators r J (Coeff p U)) (C : Laws D)
    (B : Family r k O J) (ℓ : ℕ) {l : Filter ℕ}


variable {R : Plan.Presentation.MatrixData ((full D k σ P C).pad B) p}
    {S : ∀ i, ((full D k σ P C).pad B i).Points p} {d : ℕ → ℝ}
    (hs : ((full D k σ P C).presentation B ℓ).Readout R l S d)
include hs

theorem pair_limit (a : Three) (x y : Coord p U) :
    Tendsto (fun i => Hamming.d
      ((full D k σ P C).runWord B S i (wordAt a x) * (full D k σ P C).runWord B S i (wordAt a y))
      ((full D k σ P C).runWord B S i (wordAt a (Panel.mul a x y)))) l (𝓝 0) := by
  have ht := (full D k σ P C).relation_limit B ℓ hs (u:=wordAt a x ++ wordAt a y)
    (v:=wordAt a (Panel.mul a x y)) ⟨.inl (.inr (.inl (a,x,y))),rfl⟩
  simpa only [System.runWord,MarkerWord.append] using ht

theorem addition_limit (a : Three) (x y : Coeff p U) :
    Tendsto (fun i => Hamming.d
      ((full D k σ P C).letters B S i (rootName a x) * (full D k σ P C).letters B S i (rootName a y))
      ((full D k σ P C).letters B S i (rootName a (x+y)))) l (𝓝 0) := by
  have ht := (full D k σ P C).relation_limit B ℓ hs (u:=single (rootName a x) ++ single (rootName a y))
    (v:=single (rootName a (x+y)))
    ⟨.inl (.inl (.inl (.inr (.inr (.inl (a,x,y)))))),rfl⟩
  simpa only [System.runWord,MarkerWord.append,eval_single] using ht

theorem root_second (a : Three) (x y : Coeff p U) :
    Tendsto (fun i => Atom.failure (Affine.delta (MonoidHom.id _) ((full D k σ P C).letters B S i (rootName a x))
      (Affine.delta (MonoidHom.id _) ((full D k σ P C).letters B S i (rootName a y))
        (liftColor (S i).dim (S i).f)))) l (𝓝 0) :=
  (full D k σ P C).second_limit B ℓ hs (a:=rootName a x) (b:=rootName a y) ⟨.inl (.inl (.inl (.inr (.inr (.inr (a,x,y)))))),rfl⟩

theorem guard_limit (j : J) (g : Ground r) :
    let w : W (Native r J (Coeff p U)) := rename chartName (guardWord (σ j) g)
    Tendsto (fun i => Hamming.d
      ((full D k σ P C).runWord B S i w * (full D k σ P C).letters B S i (bitName j))
      ((full D k σ P C).letters B S i (bitName j) * (full D k σ P C).runWord B S i w)) l (𝓝 0) :=
  (full D k σ P C).comm_limit B ℓ hs (u:=rename chartName (guardWord (σ j) g)) (a:=bitName j) ⟨.inl (.inl (.inl (.inl (.inr (.inr (j,g)))))),rfl⟩

theorem bit_limit (j j' : J) :
    Tendsto (fun i => Hamming.d
      ((full D k σ P C).letters B S i (bitName j) * (full D k σ P C).letters B S i (bitName j'))
      ((full D k σ P C).letters B S i (bitName j') * (full D k σ P C).letters B S i (bitName j))) l (𝓝 0) := by
  have ht := (full D k σ P C).comm_limit B ℓ hs (u:=single (bitName j)) (a:=bitName j')
    ⟨.inl (.inl (.inl (.inr (.inl (.inr (j,j')))))),rfl⟩
  simpa only [System.runWord,eval_single] using ht

theorem mixed_limit (w : ↥C) :
    Tendsto (fun i => Hamming.d
      ((full D k σ P C).runWord B S i (rename spell w.val.val)) 1) l (𝓝 0) :=
  (full D k σ P C).word_limit B ℓ hs (w:=rename spell w.val.val) ⟨.inr w,rfl⟩

theorem chart_limit (w : ↥P.chart) :
    Tendsto (fun i => Hamming.d
      ((full D k σ P C).runWord B S i (rename control w.val.val)) 1) l (𝓝 0) :=
  (full D k σ P C).word_limit B ℓ hs (w:=rename control w.val.val) ⟨.inl (.inl (.inr (.inr w))),rfl⟩

end LinearTest.Hon.Lift

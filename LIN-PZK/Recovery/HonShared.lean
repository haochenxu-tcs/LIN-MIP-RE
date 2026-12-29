import Recovery.HonAgreement

/-! # The adjacent panels are read from one and the same readout -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 240000
namespace LinearTest.Hon.Panel
open Draw Test Words BitGame ChartsRecovery Parity Filter Atom
open scoped Classical Topology

variable {r k p : ℕ} [Fact p.Prime] {O J U V : Type} [Fintype J] [Fintype U]
    [AddCommGroup U] [Module (ZMod p) U] [AddCommGroup V] [Module (ZMod p) V]
    (A : System r k J (Coeff p U)) (B : Family r k O J) (ℓ : ℕ) {l : Filter ℕ}
    {R : Plan.Presentation.MatrixData (A.pad B) p}
    (S : ∀ i, (A.pad B i).Points p) {d : ℕ → ℝ}
    (ι : V →ₗ[ZMod p] U)

def Shared (l : Filter ℕ) :=
    (∀ u : V, Close l
      (pairs A B S 0 (Pair.first ι (Pair.row u)))
      (pairs A B S 2 (Pair.second ι (Pair.row u)))) ∧
    (∀ b : ZMod p, Close l
      (pairs A B S 0 (Pair.first ι (Pair.line b)))
      (pairs A B S 1 (Pair.third (Pair.row b)))) ∧
    (∀ b : ZMod p, Close l
      (pairs A B S 2 (Pair.second ι (Pair.line b)))
      (pairs A B S 1 (Pair.third (Pair.line b))))

theorem shared (h : HasZero A B S l) : Shared A B S ι l := by
  have e₀ : BitGame.next 0 = 1 := by decide
  have e₁ : BitGame.next 1 = 2 := by decide
  have e₂ : BitGame.next 2 = 0 := by decide
  refine ⟨?_,?_,?_⟩
  · intro u
    have ht := snd_close A B S h 2 (ι u,0)
    rw [e₂] at ht
    simpa [Pair.first,Pair.second,Pair.row] using
      (fst_close A B S h 0 (ι u,0)).trans ht.symm
  · intro b
    have ht := snd_close A B S h 0 (0,b)
    rw [e₀] at ht
    simpa [Pair.first,Pair.third,Pair.row,Pair.line] using
      ht.trans (fst_close A B S h 1 (0,b)).symm
  · intro b
    have ht := snd_close A B S h 1 (0,b)
    rw [e₁] at ht
    simpa [Pair.second,Pair.third,Pair.line] using
      (fst_close A B S h 2 (0,b)).trans ht.symm

theorem full_shared (D : U →ₗ[ZMod p] Lift.TwoRing r p J) (σ : J → Shape r)
    (P : Relators r J (Coeff p U)) (C : Lift.Laws D)
    {R : Plan.Presentation.MatrixData ((Lift.full D k σ P C).pad B) p}
    {S : ∀ i, ((Lift.full D k σ P C).pad B i).Points p}
    (hs : ((Lift.full D k σ P C).presentation B ℓ).Readout R l S d) :
    Shared (Lift.full D k σ P C) B S ι l :=
  shared _ B S ι (full_zero B ℓ D σ P C hs)

end LinearTest.Hon.Panel

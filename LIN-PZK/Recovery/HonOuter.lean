import Recovery.HonRepresentation
import Recovery.HonAssignment

/-! # Perfect honest strategies for the panel and all true mixed words. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
namespace LinearTest.Hon.Panel
open Draw Test Words BitGame SemidirectProduct ChartsRecovery
open scoped Classical

variable {r k : ℕ} {O J V : Type} [Fintype J]
  {p : ℕ} [Fact p.Prime] [AddCommGroup V] [Module (ZMod p) V]


variable [Fintype V] (B : Family r k O J) (i : ℕ) (S : O → Shape r)
  (M : ℕ) (f : (B.plan i).HonestTable S M)
  (L : V →ₗ[ZMod p] Ent (B.plan i) M p)


include L in
theorem all_pass (σ : J → Shape r)
    (hσ : ∀ j, S ((B.plan i).ty (B.e i j,0)) = σ j) (R : Relators r J (Coeff p V)) (ℓ : ℕ) :
    let A := system k p σ V R
    ∃ y : (A.pad B i).Auxiliary M p,
      (∀ z, (A.pad B i).passes S M p f y ((A.presentation B ℓ).v i z)) ∧
      (A.pad B i).Anchored S M p f y ((A.presentation B ℓ).name i) :=
  (system k p σ V R).all_pass B i S M p f (entry L) ℓ
    (system_valid B i S M f L σ hσ R)

end LinearTest.Hon.Panel


namespace LinearTest.Hon.Lift
open Draw Test Words BitGame SemidirectProduct ChartsRecovery Panel
open scoped Classical

variable {r k p : ℕ} [Fact p.Prime] {O J U : Type} [Fintype J]
  [AddCommGroup U] [Module (ZMod p) U]


variable [Fintype U]
  (B : Family r k O J) (i : ℕ) (V : O → Shape r)
  (M : ℕ) (f : (B.plan i).HonestTable V M) (D : U →ₗ[ZMod p] TwoRing r p J)


theorem full_pass (σ : J → Shape r)
    (hσ : ∀ j, V ((B.plan i).ty (B.e i j,0)) = σ j)
    (R : Relators r J (Coeff p U)) (C : Laws D) (ℓ : ℕ) :
    let A := full D k σ R C
    ∃ y : (A.pad B i).Auxiliary M p,
      (∀ z, (A.pad B i).passes V M p f y ((A.presentation B ℓ).v i z)) ∧
      (A.pad B i).Anchored V M p f y ((A.presentation B ℓ).name i) := by
  apply (full D k σ R C).all_pass B i V M p f (entry (linearRep B i V M f D)) ℓ
  apply both_valid
  · exact system_valid B i V M f _ σ hσ R
  · exact raw_valid B i V M f D C

theorem full_aux (B : Family r k O J) (V : O → Shape r) (σ : J → Shape r)
    (hσ : ∀ i j, V ((B.plan i).ty (B.e i j,0)) = σ j)
    (R : Relators r J (Coeff p U)) (C : Laws D) (ℓ i : ℕ) :
    let A := full D k σ R C
    ∃ N : ℕ, 0 < N ∧
      ∀ (M : ℕ) [NeZero M], 1024 ∣ M → N ∣ M →
      ∀ f : (A.pad B i).HonestTable V M, (A.pad B i).Exact V M f →
        ∃ y : (A.pad B i).Auxiliary M p,
          (∀ z, (A.pad B i).passes V M p f y ((A.presentation B ℓ).v i z)) ∧
          (A.pad B i).Anchored V M p f y ((A.presentation B ℓ).name i) :=
  ⟨1,Nat.one_pos,fun M _ _ _ f _ => full_pass B i V M f D σ (hσ i) R C ℓ⟩

end LinearTest.Hon.Lift


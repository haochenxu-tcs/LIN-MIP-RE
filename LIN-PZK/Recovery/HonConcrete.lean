import Recovery.HonOuter
import Recovery.HonMandatory

/-! # Perfect realization including fixed chart conjugations. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
namespace LinearTest.Hon.Generate
open Draw Test Words BitGame SemidirectProduct ChartsRecovery Panel Lift Matrix
open scoped Classical Matrix

variable {r k p : ℕ} [Fact p.Prime] {J O : Type} [Fintype J]


theorem concrete_aux (B : Family r k O J) (V : O → Shape r)
    (p : ℕ) [Fact p.Prime] (σ : J → Shape r)
    (hσ : ∀ i j, V ((B.plan i).ty (B.e i j,0)) = σ j)
    (R : Relators r J (H r p J)) (C : Laws (directionMap r p J)) (ℓ i : ℕ) :
    let A := concrete k p σ R C
    ∃ N : ℕ, 0 < N ∧
      ∀ (M : ℕ) [NeZero M], 1024 ∣ M → N ∣ M →
      ∀ f : (A.pad B i).HonestTable V M, (A.pad B i).Exact V M f →
        ∃ y : (A.pad B i).Auxiliary M p,
          (∀ z, (A.pad B i).passes V M p f y ((A.presentation B ℓ).v i z)) ∧
          (A.pad B i).Anchored V M p f y ((A.presentation B ℓ).name i) :=
  full_aux (directionMap r p J) B V σ hσ R (required r p J ∪ C) ℓ i

end LinearTest.Hon.Generate


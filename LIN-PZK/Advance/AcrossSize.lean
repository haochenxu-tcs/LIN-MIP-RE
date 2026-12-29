import Advance.AcrossStore

/-! # Ambient loss bounds using the same counting type throughout. -/
noncomputable section
namespace LinearTest.Path
open Equiv Filter ExpanderMass PanelRepair Expand
open scoped Classical Topology
set_option maxHeartbeats 75000
namespace Halo
variable {C Z : Type} {X W V : C → Type}
    [Fintype C] [Fintype Z] [Nonempty Z] [∀ c, Fintype (W c)]
    (e : ∀ c, X c ↪ Z) (α : ∀ c, X c ↪ W c) (γ : ∀ c, V c ↪ W c)

def loss (ε : ℝ) : Prop :=
  density (Set.range (base Z (Pieces α)))ᶜ ≤ ε ∧
  density (missing (core e α γ)) ≤ density (missing e) + ε

theorem bound [∀ c, Nonempty (W c)] (h : Separate e) {ε : ℝ} (he : 0 ≤ ε)
    (ha : ∀ c, density (Set.range (α c))ᶜ ≤ ε)
    (hg : ∀ c, density (Set.range (γ c))ᶜ ≤ ε) : loss e α γ ε :=
  ⟨added_small e α h he ha,missing_small e α γ h he hg⟩

end Halo

namespace Store
variable {Γ I J X : Type} [Fintype I] [Fintype X] [Nonempty X] {a : I → Γ} {h δ ε : ℝ}
    (S : Stage a h X)
    {M : ∀ A, Marks J I (S.Space A) (S.action A ∘ a) δ}
    (R : ∀ A, Tile (M A) h ε)

theorem budget (he : 0 ≤ ε) :
    Halo.loss (raw S) (fun A => (R A).e) (rest S R) ε := by
  haveI : ∀ A, Nonempty (R A).Z := fun A => ⟨(R A).ne.choose⟩
  exact Halo.bound (raw S) (fun A => (R A).e) (rest S R) (raw_separate S) he
    (fun A => (R A).full) (fun A => (R A).kept)
end Store
end LinearTest.Path

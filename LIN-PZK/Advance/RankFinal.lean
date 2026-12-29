import Advance.RankExpectation
import Advance.RankOffdiag
import Advance.RankCP
import Advance.RankProduct

/-! Concrete fixed-presentation interface to the remaining matrix reconstruction. -/
noncomputable section
namespace LinearTest.Recovery
open Draw Draw.Plan Draw.Plan.Presentation Table8 Internal Internal.Improvement
open scoped Classical Topology Matrix
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
attribute [local irreducible] Hon.System.time Hon.System.span
variable (W : Universal) (p : ℕ) [Fact p.Prime]
    (R : Lists W p) (C : OuterLists W p) (Z : Relations W p)

theorem rank_algebras
    (hz : RelativeT.Property (Presented (Hon.equations Z)) ⊤)
    (hrec : WalkReconstruction) : Algebras W p R C Z := by
  letI : Fintype (checks W p R C Z).K := inferInstanceAs (Fintype (Hon.Slot (Ix W p)))
  exact rank_matrix_step (checks W p R C Z) (reads_relations W p R C Z) hz hrec

theorem rank_algebras_offdiag
    (hz : RelativeT.Property (Presented (Hon.equations Z)) ⊤)
    (hoff : OffdiagReconstruction) : Algebras W p R C Z :=
  rank_algebras W p R C Z hz (offdiag_reconstruction.mp hoff)

end LinearTest.Recovery


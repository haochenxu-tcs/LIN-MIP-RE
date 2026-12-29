import Recovery.TUpgrade
import Recovery.BridgeCover

/-! # From elementary-group property (T) to the exact phase relations -/
namespace LinearTest.Kazhdan.Cover

theorem tag_relations (I : Type) [Fintype I]
    (h : RelativeT.Property (Tag.EL (MonoidAlgebra ℤ (FreeGroup I)) BitGame.Three) ⊤) :
    ∃ Z : Finset (Hon.Equation I), RelativeT.Property (Internal.Presented (Hon.equations Z)) ⊤ :=
  Recovery.phase_cover I (Levi.TagPart.tag h)

end LinearTest.Kazhdan.Cover

namespace LinearTest.Recovery

theorem finite_tag (I : Type) [Fintype I] :
    ∃ Z : Finset (Hon.Equation I), RelativeT.Property (Internal.Presented (Hon.equations Z)) ⊤ :=
  Kazhdan.Cover.tag_relations I (Kazhdan.Upgrade.el_property I)

end LinearTest.Recovery

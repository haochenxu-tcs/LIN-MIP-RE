import Advance.CanonAlias
import Advance.Alias
import Advance.CanonAccess
import LinearTest.Upper

/-! The converse with no numbering or computability assumptions on
the original description. The only effective data are the sampler
messages and the row fields, independently of any value threshold. -/
namespace LinearTest.Canon.Effective

variable {X : Type} [Primcodable X] {F : X → Sampler} {G : X → Game.LCS}
    {L : X → Prop} (h : Effective F) (hm : ∀ x, Nonempty (Models (F x) (G x)))
include h hm

theorem strict_re (q : ℚ) : REPred fun x => (q : ℝ) < Game.value (G x) := by
  refine (h.access.strict_re q).of_eq fun x => ?_
  obtain ⟨m⟩ := hm x
  rw [m.sameDraw.value]

theorem lin_upper {s : ℝ} (hs : s < 1)
    (hy : ∀ x, L x → Game.attained (G x))
    (hn : ∀ x, ¬ L x → Game.value (G x) ≤ s) : REPred L := by
  apply Flat.lin_upper h.access hs
  · intro x hx
    obtain ⟨m⟩ := hm x
    exact m.sameDraw.attained.mpr (hy x hx)
  · intro x hx
    obtain ⟨m⟩ := hm x
    exact m.sameDraw.value.trans_le (hn x hx)

end LinearTest.Canon.Effective

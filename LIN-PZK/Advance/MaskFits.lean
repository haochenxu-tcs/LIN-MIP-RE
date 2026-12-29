import Advance.MaskStep
import Advance.AcrossFits
import Recovery.FrPatch
/-! Equality for every mask, uniformly in both alphabet sizes.
The comparison is applied in each direction after one change of frame. -/
noncomputable section
namespace LinearTest.BitGame
open Character Equiv ExpanderMass Finset Filter
open scoped BigOperators Classical Topology
set_option maxHeartbeats 400000
variable {X Y B Ω : Type} [Fintype X] [Fintype Y] [CommGroup B] {p : ℕ} [Fact p.Prime]
    {ε δ : ℝ}

variable {P Q : Patch Ω B p} {j : Fin P.size → X} {i : Fin Q.size → Y}

theorem maskCost_threshold {k : ℕ} {s : ℕ → ℝ}
    (hs : Tendsto s atTop (𝓝 0)) (hp : ∀ i, 0 < s i) (hd : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ ∀ᶠ n in atTop, maskCost k (s n) t < δ := by
  have h := (maskCost_zero k hs hs).eventually_lt_const hd
  obtain ⟨m,hm⟩ := h.exists
  refine ⟨s m,hp m,?_⟩
  filter_upwards [hs.eventually_lt_const (hp m)] with i hi
  apply lt_of_le_of_lt _ hm
  dsimp only [maskCost]
  gcongr

theorem Models.same [Nonempty X] [Nonempty Y] {e : X ↪ Ω} {f : Y ↪ Ω}
    {U : Perm Ω} {F : Ω → ZMod p} {V : B → Perm X} {W : B → Perm Y}
    (hP : Models P j (F ∘ e) V δ ε) (hQ : Models Q i (F ∘ f) W δ ε)
    {t : ℝ} {k : ℕ} (hf : Path.Fits e f U F V W t)
    (hg : Path.Fits f e U⁻¹ F W V t) (hd : maskCost k ε t < δ) : sig k P = sig k Q := by
  funext w
  apply propext
  exact ⟨hQ.agree hP (Path.jump f e U⁻¹) hg.pull hg.color hg.shift hd w,
    hP.agree hQ (Path.jump e f U) hf.pull hf.color hf.shift hd w⟩

end LinearTest.BitGame

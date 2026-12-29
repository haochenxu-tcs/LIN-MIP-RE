import IndexedSource

/-!
# The sharp games, independent of the choice of public names

The same constant works for all codes. The converse holds for any gap
below one, using the known behavior of the very same finite game family.
-/
noncomputable section
namespace PZK.Input.Index
open LinearTest LinearTest.Game Blocks Filter Nat.Partrec Transducer
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 700000

namespace Source
variable {P : Parameters} {c : Code} (G : Source P c)

def output := transform G.family G.width

theorem size : Sharp G.output := G.short.output G.width

theorem oneFour : OneFour G.output := fun x => game_arity _ (G.width x)
theorem full : Full G.output :=
  fun x => ⟨game_surj _ (G.width x),game_covered _ (G.width x)⟩
theorem arity (x : Word) : ArityFour (G.output x) := by
  intro r
  rcases G.oneFour x r with h | h <;> omega

def pad (x : Word) : Fin (G.output x).vars := pin (G.family x)

theorem yes (x : Word) (hx : acceptsCode c x) :
    ∃ T : Strategy (G.output x), score T = 1 ∧ Exact T (rule (G.output x) (G.pad x)) :=
  lemma_10_5 _ (G.width x) ((G.same x).attained.mpr (P.yes _ hx))

theorem loss (x : Word) :
    1 - value (P.family c x) ≤ (256*Branches.C₀) * (1-value (G.output x)) := by
  rw [← (G.same x).value]
  exact value_recovery _ (G.width x) (recover_strategy _ (G.width x))

theorem no {s : ℝ} (h : ∀ u : Instance, ¬Halt u.E → value (P.source u) ≤ s)
    (x : Word) (hx : ¬acceptsCode c x) :
    value (G.output x) ≤ 1 - (1-s)/(256*Branches.C₀) :=
  transformed_sound recovery_constant (G.loss x) (h _ hx)

theorem upper {s : ℝ} (hs : s < 1) {L : Language}
    (hy : ∀ x, L x → attained (G.output x))
    (hn : ∀ x, ¬L x → value (G.output x) ≤ s) : L ∈ RE := by
  obtain ⟨b,hb,hb',h⟩ := P.gap
  have hlt := (PZK.threshold hb hb' recovery_constant).2
  rw [← languages]
  refine ⟨c,funext fun x => propext ⟨fun ha => ?_,fun hx => ?_⟩⟩
  · obtain ⟨T,ht,_⟩ := G.yes x ha
    by_contra hx
    exact (not_le_of_gt hs) ((attained_value (G:=G.output x) ⟨T,ht⟩).symm.trans_le (hn x hx))
  · by_contra ha
    exact (not_le_of_gt hlt) ((attained_value (hy x hx)).symm.trans_le (G.no h x ha))

end Source

namespace Parameters
variable (P : Parameters)

theorem threshold_all : ∃ s : ℝ, 0 < s ∧ s < 1 ∧
    ∀ c (G : Source P c), (∀ x, acceptsCode c x →
      ∃ T : Strategy (G.output x), score T = 1 ∧ Exact T (rule (G.output x) (G.pad x))) ∧
      ∀ x, ¬acceptsCode c x → value (G.output x) ≤ s := by
  obtain ⟨s,hs,hs',h⟩ := P.gap
  obtain ⟨hp,ht⟩ := PZK.threshold hs hs' recovery_constant
  exact ⟨_,hp,ht,fun _ G => ⟨G.yes,G.no h⟩⟩

end Parameters

end PZK.Input.Index

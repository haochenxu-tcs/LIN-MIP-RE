import LinearTest.BitTable
import LinearTest.RationalSearch
import LinearTest.Reduction

/-!
# The upper inclusion, P §6

The computation hypothesis is only on the finite description of each
game, independent of the threshold and of the strategies. It suffices
even when there is no time bound on the verifier.
-/
namespace LinearTest.Flat
open Game

variable {X : Type} [Primcodable X] {G : X → LCS} {L : X → Prop}

theorem ClockAccess.strict_re (hg : ClockAccess G) (q : ℚ) :
    REPred fun x => (q : ℝ) < value (G x) := by
  obtain ⟨t, ht, hf⟩ := clock_table hg
  obtain ⟨p, hp, hu, hg'⟩ := compile ht G hf
  exact strict_re_of_access hp hu hg' q

/-- A fixed gap, with completeness expressed in terms of the supremum. -/
theorem gap_upper (hg : ClockAccess G) {s c : ℝ} (hs : s < c)
    (hy : ∀ x, L x → c ≤ value (G x))
    (hn : ∀ x, ¬L x → value (G x) ≤ s) : REPred L := by
  obtain ⟨q, hl, hu⟩ := exists_rat_btwn hs
  refine (hg.strict_re q).of_eq fun x => ⟨fun hx => ?_, fun hx => hu.trans_le (hy x hx)⟩
  by_contra h
  exact (not_lt.mpr (hn x h)) (hl.trans hx)

/-- Perfect completeness in the original finite-dimensional strategy model. -/
theorem lin_upper (hg : ClockAccess G) {s : ℝ} (hs : s < 1)
    (hy : ∀ x, L x → attained (G x))
    (hn : ∀ x, ¬L x → value (G x) ≤ s) : REPred L :=
  gap_upper hg hs (fun x hx => (attained_value (hy x hx)).ge) hn

theorem lin_upper_binary {L : List Bool → Prop}
    (h : ∃ (G : List Bool → LCS) (s : ℝ), ClockAccess G ∧ s < 1 ∧
      (∀ x, L x → attained (G x)) ∧ (∀ x, ¬ L x → value (G x) ≤ s)) :
    REPred L := by
  obtain ⟨_, _, hg, hs, hy, hn⟩ := h
  exact lin_upper hg hs hy hn

end LinearTest.Flat

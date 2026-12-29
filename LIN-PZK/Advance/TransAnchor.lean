import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Choose

/-! Choose a common minimum-weight representative of each equivalence
class supported on a finite set. Empty types and empty retained sets are
allowed. Ties are resolved once for each finite subset. -/
namespace LinearTest.Internal.Improvement

theorem choose_anchor {I : Type} [Fintype I] {t : Finset I} {R : I → I → Prop}
    (w : I → ℝ) (hre : ∀ i ∈ t, R i i) (hs : ∀ i j, R i j → R j i)
    (ht : ∀ i j k, R i j → R j k → R i k)
    (hret : ∀ i j, R i j → i ∈ t ∧ j ∈ t) :
    ∃ o : I → I, (∀ i ∈ t, R (o i) i) ∧ (∀ i ∈ t, w (o i) ≤ w i) ∧
      ∀ i j, R i j → o i = o j := by
  classical
  let s (i : I) := t.filter (fun j => R j i)
  have H (i : I) (hi : i ∈ t) : i ∈ s i := Finset.mem_filter.mpr ⟨hi,hre i hi⟩
  have hne (i : I) (hi : i ∈ t) : (s i).Nonempty := ⟨i,H i hi⟩
  choose pick hp hw using fun u : {u : Finset I // u.Nonempty} =>
    Finset.exists_min_image u.val w u.property
  let o (i : I) := if hi : i ∈ t then pick ⟨s i,hne i hi⟩ else i
  refine ⟨o,?_,?_,?_⟩
  · intro i hi
    unfold o
    rw [dif_pos hi]
    exact (Finset.mem_filter.mp (hp ⟨s i,hne i hi⟩)).2
  · intro i hi
    unfold o
    rw [dif_pos hi]
    exact hw ⟨s i,hne i hi⟩ i (H i hi)
  · intro i j hij
    obtain ⟨hi,hj⟩ := hret i j hij
    have he : s i = s j := by
      ext k
      simp only [s,Finset.mem_filter]
      exact and_congr_right fun _ => ⟨fun h => ht _ _ _ h hij,fun h => ht _ _ _ h (hs _ _ hij)⟩
    unfold o
    rw [dif_pos hi,dif_pos hj]
    exact congrArg pick (Subtype.ext he)

end LinearTest.Internal.Improvement

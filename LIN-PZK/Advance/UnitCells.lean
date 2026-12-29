import Advance.UnitQueries

/-! Sum identities for label errors with arbitrary uncovered points.
Completing a label by the original map on the halo avoids an extraneous
error term. The completed map need not be bijective. -/
noncomputable section
namespace LinearTest.Path
open Matrix Finset Equiv
open scoped Matrix Classical
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace

variable {Z I : Type} [Fintype Z] [Fintype I]
  {B : I → Type} [∀ i, Fintype (B i)] {L : I → Type}
  (e : ∀ i, B i → Z)
  (he : Function.Injective (fun p : Σ i, B i => e p.1 p.2))
  (s : ∀ i, L i → B i → Z)
  (hs : ∀ i x, Function.Injective (fun a => s i a x))


def completeShifts (V : Z → Z) (a : ∀ i, L i) (z : Z) : Z :=
  if h : ∃ p : Σ i, B i, e p.1 p.2 = z then s h.choose.1 (a h.choose.1) h.choose.2 else V z

omit [Fintype Z] in
include he in
theorem completeShifts_at (V : Z → Z) (a : ∀ i, L i) (i : I) (x : B i) :
    completeShifts e s V a (e i x) = s i (a i) x := by
  have h : ∃ p : Σ i, B i, e p.1 p.2 = e i x := ⟨⟨i,x⟩,rfl⟩
  have hp : h.choose = (⟨i,x⟩ : Σ i, B i) := he h.choose_spec
  rw [completeShifts,dif_pos h,hp]

def pointDisagree (V W : Z → Z) (z : Z) : ℝ :=
  if V z = W z then 0 else 1

omit [Fintype Z] in
theorem pointDisagree_nonneg (V W : Z → Z) (z : Z) :
    0 ≤ pointDisagree V W z := by
  unfold pointDisagree
  split <;> norm_num

omit [Fintype Z] in
private theorem disagreeIndicator (a b : Z) :
    (if a=b then (0:ℝ) else 1) = if a≠b then 1 else 0 := by
  by_cases h : a=b <;> simp [h]

theorem sum_pointDisagree (V W : Z → Z) :
    ∑ z, pointDisagree V W z = ((univ.filter fun z => V z ≠ W z).card : ℝ) := by
  simp only [pointDisagree,disagreeIndicator]
  rw [← sum_filter]
  simp

omit [Fintype Z] in
include he in
theorem sum_columns (f : Z → ℝ) :
    ∑ i, ∑ x, f (e i x) = ∑ z ∈ univ.image (fun p : Σ i, B i => e p.1 p.2), f z := by
  rw [sum_image he.injOn,Fintype.sum_sigma]

include he in
theorem sum_columns_le (f : Z → ℝ) (hf : ∀ z, 0 ≤ f z) :
    ∑ i, ∑ x, f (e i x) ≤ ∑ z, f z := by
  rw [sum_columns e he]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun z _ _ => hf z)

include he in
theorem completeShifts_errors [∀ i, Fintype (L i)] (V : Z → Z) (a : ∀ i, L i) :
    ∑ z, pointDisagree V (completeShifts e s V a) z = shiftErrors e s V a := by
  let g := fun p : Σ i, B i => e p.1 p.2
  let f := pointDisagree V (completeShifts e s V a)
  have hm : ∑ z, f z = ∑ z ∈ univ.image g, f z := by
    refine (sum_subset (subset_univ _) (fun z _ hz => ?_)).symm
    have hn : ¬∃ p : Σ i, B i, e p.1 p.2 = z := fun h => hz
      (mem_image.mpr ⟨h.choose,mem_univ _,h.choose_spec⟩)
    simp [f,pointDisagree,completeShifts,hn]
  rw [hm,← sum_columns e he]
  apply sum_congr rfl
  intro i _
  simp only [f,pointDisagree,completeShifts_at e he]
  simp only [disagreeIndicator]
  rw [← sum_filter]
  simp

end LinearTest.Path

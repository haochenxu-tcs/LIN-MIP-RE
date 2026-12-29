import Advance.UnitModal
import LinearTest.InternalUniform

/-! The same output shift works against every comparison matrix.
The sum runs over disjoint components, with no covering hypothesis. -/
noncomputable section
namespace LinearTest.Path
open Matrix Finset Equiv
open scoped Matrix Classical
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
variable {X Z A : Type} [Fintype X] [Fintype Z] [Fintype A]


variable {I : Type} [Fintype I] {B : I → Type} [∀ i, Fintype (B i)]
  {L : I → Type} [∀ i, Fintype (L i)] [∀ i, Nonempty (L i)]
  (e : ∀ i, B i → Z)
  (he : Function.Injective (fun p : Σ i, B i => e p.1 p.2))
  (s : ∀ i, L i → B i → Z)
  (hs : ∀ i x, Function.Injective (fun a => s i a x))

include he in
theorem disjoint_columns (M : Matrix Z Z ℂ) :
    ∑ i, ‖M.submatrix id (e i)‖^2 ≤ ‖M‖^2 := by
  simp only [HS.sq_entries,Matrix.submatrix_apply,id_eq]
  rw [sum_comm (s := (univ : Finset I))]
  apply sum_le_sum
  intro z _
  rw [← Fintype.sum_sigma (f:=fun p : Σ i, B i => ‖M z (e p.1 p.2)‖^2)]
  let g := fun p : Σ i, B i => e p.1 p.2
  calc
    _ = ∑ w ∈ univ.image g, ‖M z w‖^2 := (sum_image he.injOn).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _

def columnShifts (M : Matrix Z Z ℂ) : Prop :=
  ∀ i, ∃ c, M.submatrix id (e i) = shiftCombination (s i) c

def shiftErrors (V : Z → Z) (a : ∀ i, L i) : ℝ :=
  ∑ i, ((univ.filter fun x => V (e i x) ≠ s i (a i) x).card : ℝ)

include he hs in
theorem choose_shifts (V : Z → Z) :
    ∃ a : ∀ i, L i,
      (∀ i b, agreements (V ∘ e i) (s i b) ≤ agreements (V ∘ e i) (s i (a i))) ∧
      ∀ M, columnShifts e s M → shiftErrors e s V a ≤ ‖pointColumns V - M‖^2 := by
  choose a ha hb using fun i => modal_label (s i) (hs i) (V ∘ e i)
  refine ⟨a,ha,fun M hM => ?_⟩
  refine le_trans ?_ (disjoint_columns e he (pointColumns V - M))
  apply sum_le_sum
  intro i _
  obtain ⟨c,hc⟩ := hM i
  change _ ≤ ‖pointColumns (V ∘ e i) - M.submatrix id (e i)‖^2
  rw [hc]
  exact hb i c

include he hs in
theorem weighted_shifts {Q : Type} [Fintype Q] [DecidableEq Z]
    (V : Q → Z → Z) :
    ∃ a : Q → ∀ i, L i,
      (∀ q i b, agreements (V q ∘ e i) (s i b) ≤
        agreements (V q ∘ e i) (s i (a q i))) ∧
      ∀ (M : Q → Matrix Z Z ℂ), (∀ q, columnShifts e s (M q)) →
      ∀ μ : Q → ℝ, (∀ q, 0 ≤ μ q) →
        ∑ q, μ q * (shiftErrors e s (V q) (a q) / Fintype.card Z) ≤
          ∑ q, μ q * Internal.delta (pointColumns (V q)) (M q)^2 := by
  choose a ha hb using fun q => choose_shifts e he s hs (V q)
  refine ⟨a,ha,fun M hM μ hμ => ?_⟩
  apply sum_le_sum
  intro q _
  refine mul_le_mul_of_nonneg_left ?_ (hμ q)
  rw [Internal.delta,div_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  exact div_le_div_of_nonneg_right (hb q _ (hM q)) (Nat.cast_nonneg _)

end LinearTest.Path

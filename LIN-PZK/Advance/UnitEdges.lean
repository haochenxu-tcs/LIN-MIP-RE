import Advance.UnitCells
set_option maxHeartbeats 500000

/-! Transport across matched cells. The failure mass of a fixed rule is
bounded by the forward square error, the two modal errors, and the error
of intertwining the two external queries. -/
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


variable (good : Finset I) (k : I → I) (θ : ∀ i, L i → L (k i)) (K : Perm Z)

def edgeDisagree (B : I → Type) [∀ i, Fintype (B i)] (a b : ∀ i, L i) : ℝ :=
  ∑ i ∈ good, if θ i (a i) = b (k i) then 0 else (Fintype.card (B i) : ℝ)

def edgeError (a : ∀ i, L i) : ℝ :=
  ∑ i ∈ good, ∑ x, if ∃ y, K (e i x) = e (k i) y ∧
      K (s i (a i) x) = s (k i) (θ i (a i)) y then (0 : ℝ) else 1

include he hs in
theorem transport_shifts [∀ i, Fintype (L i)] (V W : Z → Z) (a b : ∀ i, L i) :
    edgeDisagree (B:=B) good k θ a b ≤ edgeError e s good k θ K a +
      shiftErrors e s V a + shiftErrors e s W b +
      ((univ.filter fun z => K (V z) ≠ W (K z)).card : ℝ) := by
  let A := completeShifts e s V a
  let D := completeShifts e s W b
  let F := fun z => pointDisagree V A z
  let G := fun z => pointDisagree W D (K z)
  let R := pointDisagree (K ∘ V) (W ∘ K)
  let M := fun i (x : B i) => ∃ y, K (e i x) = e (k i) y ∧
      K (s i (a i) x) = s (k i) (θ i (a i)) y
  have part (r : Z → ℝ) (hr : ∀ z, 0 ≤ r z) :
      ∑ i ∈ good, ∑ x, r (e i x) ≤ ∑ z, r z :=
    le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
      sum_nonneg fun _ _ => hr _) (sum_columns_le e he r hr)
  have hF : ∑ i ∈ good, ∑ x, F (e i x) ≤ shiftErrors e s V a :=
    (part F (fun _ => pointDisagree_nonneg _ _ _)).trans_eq
      (completeShifts_errors e he s V a)
  have hG : ∑ i ∈ good, ∑ x, G (e i x) ≤ shiftErrors e s W b := by
    apply (part G (fun _ => pointDisagree_nonneg _ _ _)).trans_eq
    exact (Equiv.sum_comp K (pointDisagree W D)).trans (completeShifts_errors e he s W b)
  have hR : ∑ i ∈ good, ∑ x, R (e i x) ≤ ((univ.filter fun z => K (V z) ≠ W (K z)).card : ℝ) :=
    (part R (fun _ => pointDisagree_nonneg _ _ _)).trans_eq
      (sum_pointDisagree (K ∘ V) (W ∘ K))
  refine le_trans ?_ (add_le_add (add_le_add (add_le_add le_rfl hF) hG) hR)
  unfold edgeError edgeDisagree
  rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  have h0 : (if θ i (a i) = b (k i) then (0:ℝ) else Fintype.card (B i)) =
      ∑ _ : B i, if θ i (a i) = b (k i) then (0:ℝ) else 1 := by
    by_cases h : θ i (a i) = b (k i) <;> simp [h]
  rw [h0]
  apply sum_le_sum
  intro x _
  have h1 : 0 ≤ F (e i x) := pointDisagree_nonneg _ _ _
  have h2 : 0 ≤ G (e i x) := pointDisagree_nonneg _ _ _
  have h3 : 0 ≤ R (e i x) := pointDisagree_nonneg _ _ _
  change _ ≤ (if M i x then (0:ℝ) else 1) + _ + _ + _
  by_cases hm : M i x
  · rw [if_pos hm]
    obtain ⟨y,hy,hz⟩ := hm
    by_cases hf : V (e i x) = A (e i x)
    · by_cases hg : W (K (e i x)) = D (K (e i x))
      · by_cases hr : K (V (e i x)) = W (K (e i x))
        · have hEq : θ i (a i) = b (k i) := by
            apply hs _ y
            change s (k i) (θ i (a i)) y = s (k i) (b (k i)) y
            rw [← hz]
            rw [hf,hg,hy] at hr
            rw [show A _ = _ from completeShifts_at e he s V a i x,
              show D _ = _ from completeShifts_at e he s W b (k i) y] at hr
            exact hr
          rw [if_pos hEq]
          linarith
        · have heq : R (e i x) = 1 := if_neg hr
          split <;> linarith
      · have heq : G (e i x) = 1 := if_neg hg
        split <;> linarith
    · have heq : F (e i x) = 1 := if_neg hf
      split <;> linarith
  · rw [if_neg hm]
    split <;> linarith

end LinearTest.Path

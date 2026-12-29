import Advance.UnitMode

/-! Quantitative transport in mean for nonnegative test weights.
The matrix error need only tend to zero in mean norm, not in mean
squared norm. No uniform approximation over the queries is needed. -/
noncomputable section
namespace LinearTest.Path.Halo
open Matrix Finset Equiv PanelRepair ExpanderMass
open scoped Matrix Classical Topology
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
set_option maxHeartbeats 750000

variable {Z I : Type} [Fintype Z] [Fintype I]
  {B : I → Type} [∀ i, Fintype (B i)]
  {L : I → Type} [∀ i, Group (L i)] [∀ i, Fintype (L i)]
  (e : ∀ i, B i ↪ Z) (he : Separate e) (P : ∀ i, Free (L i) (B i))

variable [Nonempty Z] [DecidableEq Z]

def mistakes (V : Z → Z) :=
  shiftErrors (fun i => e i) (shifts e P) V (mode e P V) / Fintype.card Z

include he in
theorem mean_mistakes (V : Z → Z) (M : Matrix Z Z ℂ)
    (hm : columnShifts (fun i => e i) (shifts e P) M) :
    mistakes e P V ≤ Internal.delta (pointColumns V) M := by
  let r := Internal.delta (pointColumns V) M
  by_cases hr : r ≤ 1
  · have hn : 0 ≤ r := div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
    have hsq : r^2 ≤ r := by nlinarith
    refine le_trans ?_ hsq
    unfold r
    rw [Internal.delta,div_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    exact div_le_div_of_nonneg_right (mode_errors e he P V M hm) (Nat.cast_nonneg _)
  · refine le_trans ?_ (le_of_not_ge hr)
    apply (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr
    rw [one_mul,← completeShifts_errors (fun i => e i) (separate_inj e he),
      sum_pointDisagree]
    exact Nat.cast_le.mpr (card_le_card (subset_univ _))

variable (good : Finset I) (k : I → I) (θ : ∀ i, L i → L (k i)) (K : Perm Z)

def badMass (V W : Z → Z) : ℝ :=
  edgeDisagree (B:=B) good k θ (mode e P V) (mode e P W) / Fintype.card Z

omit [Fintype I] [Nonempty Z] [DecidableEq Z] in
theorem badMass_nonneg (V W : Z → Z) :
    0 ≤ badMass e P good k θ V W := by
  unfold badMass edgeDisagree
  exact div_nonneg (sum_nonneg fun _ _ => by split <;> positivity) (Nat.cast_nonneg _)

include he in
theorem mode_mean {ε : ℝ} (hε : 0 ≤ ε) (hm : edgeSmall e P good k θ K ε)
    (V W : Z → Z) (M N : Matrix Z Z ℂ)
    (hM : columnShifts (fun i => e i) (shifts e P) M)
    (hN : columnShifts (fun i => e i) (shifts e P) N) :
    badMass e P good k θ V W ≤ ε + Internal.delta (pointColumns V) M +
      Internal.delta (pointColumns W) N + density {z | K (V z) ≠ W (K z)} := by
  have h := transport_shifts (fun i => e i) (separate_inj e he) (shifts e P)
    (shifts_inj e P) good k θ K V W (mode e P V) (mode e P W)
  have he' := h.trans (add_le_add (add_le_add
    (add_le_add (edgeError_bound e he P good k θ K hε hm _) le_rfl) le_rfl) le_rfl)
  apply (div_le_div_of_nonneg_right he' (Nat.cast_nonneg (α:=ℝ) (Fintype.card Z))).trans
  rw [add_div,add_div,add_div,mul_div_cancel_right₀ _ (by positivity : (Fintype.card Z : ℝ) ≠ 0)]
  refine add_le_add (add_le_add (add_le_add le_rfl (mean_mistakes e he P V M hM))
    (mean_mistakes e he P W N hN)) ?_
  unfold density points
  apply le_of_eq
  congr 3
  ext x
  simp only [mem_filter,Set.mem_setOf_eq]

include he in
theorem mode_law {Q : Type} [Fintype Q] {ε : ℝ}
    (hε : 0 ≤ ε) (hm : edgeSmall e P good k θ K ε)
    (V W : Q → Z → Z) (M N : Q → Matrix Z Z ℂ)
    (hM : ∀ q, columnShifts (fun i => e i) (shifts e P) (M q))
    (hN : ∀ q, columnShifts (fun i => e i) (shifts e P) (N q))
    (μ : Q → ℝ) (hμ : ∀ q, 0 ≤ μ q) (h1 : ∑ q, μ q = 1) :
    ∑ q, μ q * badMass e P good k θ (V q) (W q) ≤
      ε + (∑ q, μ q * Internal.delta (pointColumns (V q)) (M q)) +
      (∑ q, μ q * Internal.delta (pointColumns (W q)) (N q)) +
      ∑ q, μ q * density {z | K (V q z) ≠ W q (K z)} := by
  have h := Finset.sum_le_sum (s:=univ) (fun q _ => mul_le_mul_of_nonneg_left
    (mode_mean e he P good k θ K hε hm (V q) (W q) _ _ (hM q) (hN q)) (hμ q))
  simp only [mul_add,sum_add_distrib,← sum_mul,h1,one_mul] at h
  exact h

end LinearTest.Path.Halo

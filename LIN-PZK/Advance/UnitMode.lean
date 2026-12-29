import Advance.UnitFree
import Advance.UnitEdges
import Advance.AcrossBasic

/-! Canonical mode of an arbitrary map on the ambient set, including maps
that do not preserve the decomposition. The resulting error bounds are
independent of the size of the family of queries or of their weights. -/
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


def mode (V : Z → Z) (i : I) :=
  (modal_label (shifts e P i) (shifts_inj e P i) (V ∘ e i)).choose

omit [Fintype I] in
theorem mode_best (V : Z → Z) (i : I) (b : L i) :
    agreements (V ∘ e i) (shifts e P i b) ≤
      agreements (V ∘ e i) (shifts e P i (mode e P V i)) :=
  (modal_label (shifts e P i) (shifts_inj e P i) (V ∘ e i)).choose_spec.1 b

include he in
theorem mode_errors (V : Z → Z) (M : Matrix Z Z ℂ)
    (hm : columnShifts (fun i => e i) (shifts e P) M) :
    shiftErrors (fun i => e i) (shifts e P) V (mode e P V) ≤ ‖pointColumns V - M‖^2 := by
  apply le_trans _ (disjoint_columns (fun i => e i) (separate_inj e he) (pointColumns V - M))
  apply sum_le_sum
  intro i _
  obtain ⟨c,hc⟩ := hm i
  change _ ≤ ‖pointColumns (V ∘ e i) - M.submatrix id (e i)‖^2
  rw [hc]
  exact (modal_label (shifts e P i) (shifts_inj e P i) (V ∘ e i)).choose_spec.2 c

variable (good : Finset I) (k : I → I) (θ : ∀ i, L i → L (k i)) (K : Perm Z)

def edgeSmall (ε : ℝ) : Prop :=
  ∀ i ∈ good, ∀ a, metric (e i) (e (k i)) K ((P i).perm a)
    ((P (k i)).perm (θ i a)) ≤ ε

include he in
theorem edgeError_bound {ε : ℝ} (hε : 0 ≤ ε) (hm : edgeSmall e P good k θ K ε)
    (a : ∀ i, L i) :
    edgeError (fun i => e i) (shifts e P) good k θ K a ≤ ε * Fintype.card Z := by
  have hcard : ∑ i ∈ good, (Fintype.card (B i) : ℝ) ≤ Fintype.card Z :=
    le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun i _ _ => Nat.cast_nonneg _)) (sum_bound e he)
  apply le_trans _ (mul_le_mul_of_nonneg_left hcard hε)
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  let R := fun x : B i => ∃ y, K (e i x) = e (k i) y ∧
    K (shifts e P i (a i) x) = shifts e P (k i) (θ i (a i)) y
  have hg : ((univ.filter fun x => ¬R x).card : ℝ) / Fintype.card (B i) ≤ ε := by
    have h := hm i hi (a i)
    unfold metric density points at h
    convert h using 4
    ext x
    simp only [mem_filter,Set.mem_setOf_eq]
    rfl
  have hh : ∑ x, (if R x then (0:ℝ) else 1) = ((univ.filter fun x => ¬R x).card : ℝ) := by
    have hv (x : B i) : (if R x then (0:ℝ) else 1) = if ¬R x then 1 else 0 := by
      by_cases h : R x <;> simp [h]
    simp only [hv]
    rw [← sum_filter]
    simp
  rcases isEmpty_or_nonempty (B i) with h|h
  · simp
  exact hh.le.trans ((div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mp hg)

include he in
theorem mode_transport {ε : ℝ} (hε : 0 ≤ ε) (hm : edgeSmall e P good k θ K ε)
    [DecidableEq Z] [Nonempty Z] (V W : Z → Z) (M N : Matrix Z Z ℂ)
    (hM : columnShifts (fun i => e i) (shifts e P) M)
    (hN : columnShifts (fun i => e i) (shifts e P) N) :
    edgeDisagree (B:=B) good k θ (mode e P V) (mode e P W) / Fintype.card Z ≤
      ε + Internal.delta (pointColumns V) M ^ 2 +
      Internal.delta (pointColumns W) N ^ 2 + density {z | K (V z) ≠ W (K z)} := by
  have h := transport_shifts (fun i => e i) (separate_inj e he) (shifts e P)
    (shifts_inj e P) good k θ K V W (mode e P V) (mode e P W)
  have he' := h.trans (add_le_add (add_le_add
    (add_le_add (edgeError_bound e he P good k θ K hε hm _) (mode_errors e he P V M hM))
    (mode_errors e he P W N hN)) le_rfl)
  apply (div_le_div_of_nonneg_right he' (Nat.cast_nonneg (α:=ℝ) (Fintype.card Z))).trans
  rw [add_div,add_div,add_div,Internal.delta,Internal.delta,div_pow,div_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [mul_div_cancel_right₀ _ (by positivity : (Fintype.card Z : ℝ) ≠ 0)]
  unfold density points
  apply le_of_eq
  congr 4
  ext x
  simp only [mem_filter,Set.mem_setOf_eq]

end LinearTest.Path.Halo

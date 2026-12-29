import Recovery.MassWalk

/-!
# A finite cut criterion for the invariant mass floor

The set B is tested in the original flag measure. We only require the
floor on cuts of asymptotically vanishing boundary. For quantitative
purposes this is written as b(1-qb) ≤ a, allowing b close to zero.
-/
noncomputable section
namespace LinearTest.Pruning.Corners
open Finset Repair Filter
open scoped BigOperators Classical Topology

variable {F V E : Type} [Fintype F] (G : Corners F V E)

def edgeGap (B : Set V) := 𝔼 i, ind (G.base i ∈ B ∧ G.head i ∉ B)

theorem edgeGap_nn (B : Set V) : 0 ≤ G.edgeGap B :=
  expect_nonneg fun _ _ => (ind_mem _).1

section Sequences
variable {X Y Z : ℕ → Type} [∀ n, Fintype (X n)]

def CutFloor (H : ∀ n, Corners (X n) (Y n) (Z n)) (q : ℕ) : Prop :=
  ∀ a : ℝ, 0 < a → ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in atTop,
    ∀ B : Set (Y n), (H n).edgeGap B ≤ η →
      (H n).Bmass B * (1 - q*(H n).Bmass B) ≤ a

end Sequences

variable {N : ℕ}

def high (h : V → ℝ) (T δ : ℝ) (j : Fin N) := {x | T + δ*j.val < h x}

private theorem crossing (u v T : ℝ) {δ : ℝ} (hd : 0 < δ) :
    (∑ j : Fin N, ind (T + δ*j.val < u ∧ ¬ T + δ*j.val < v)) ≤
      1 + (N:ℝ)/δ^2 * (u-v)^2 := by
  by_cases hl : δ ≤ u-v
  · have h : (N:ℝ) = (N:ℝ)/δ^2 * δ^2 := (div_mul_cancel₀ _ (by positivity)).symm
    have h' : (N:ℝ) ≤ (N:ℝ)/δ^2 * (u-v)^2 :=
      h.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hl 2) (by positivity))
    refine le_trans (b := ∑ _ : Fin N, (1:ℝ)) (sum_le_sum fun _ _ => (ind_mem _).2) ?_
    simpa using h'.trans (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1))
  refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
  let P : Fin N → Prop := fun j => T + δ*j.val < u ∧ ¬ T + δ*j.val < v
  have no (i j : Fin N) (hi : P i) (hj : P j) (h : i < j) : False := by
    have h' : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from h)
    linarith only [not_lt.mp hi.2,hj.1,hl,mul_le_mul_of_nonneg_left h' hd.le]
  change (∑ j, ind (P j)) ≤ 1
  by_cases hex : ∃ j, P j
  · obtain ⟨j,hj⟩ := hex
    rw [sum_eq_single_of_mem j (mem_univ _)]
    · exact (ind_mem _).2
    · intro i _ hij
      have hi : ¬ P i := fun hi =>
        (lt_or_gt_of_ne hij).elim (no i j hi hj) (no j i hj hi)
      simp [ind,hi]
  · push_neg at hex
    simp [ind,hex]

theorem sum_crossings (h : V → ℝ) (T : ℝ) {δ : ℝ} (hd : 0 < δ) :
    (∑ j : Fin N, G.edgeGap (high h T δ j)) ≤ 1 + (N:ℝ)/δ^2 * (2 * G.diss h) := by
  unfold edgeGap
  rw [← expect_sum_comm]
  calc
    _ ≤ (𝔼 i, (1 + (N:ℝ)/δ^2 * (h (G.base i)-h (G.head i))^2)) :=
      expect_le_expect fun i _ => crossing _ _ _ hd
    _ ≤ _ := by
      rw [expect_add_distrib,← mul_expect,G.diss_edge]
      exact add_le_add (flag_const_le (F:=F) zero_le_one) le_rfl

end LinearTest.Pruning.Corners

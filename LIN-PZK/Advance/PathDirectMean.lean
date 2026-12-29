import Advance.TransCutRank

/-! # Old-site errors after the signal cut and rank regrouping
The factor 288 comes from the lower bound on the signal mass.
There are no factors proportional to the number of ranks or to the
number of distinct queried addresses. -/
noncomputable section
set_option maxHeartbeats 250000
namespace LinearTest.Expand.Stage.Cut
open Finset BitGame ExpanderMass Regroup
open scoped Classical BigOperators

theorem weighted_exchange {I Z : Type} [Fintype I] [Fintype Z] {X : I → Type}
    [∀ j, Fintype (X j)] {k : ℕ} (μ : I → ℝ) (E : ∀ j, Z → Fin k → X j → ℝ) :
    (∑ j, μ j * (𝔼 z, 𝔼 x, ∑ i, E j z i x)) =
      𝔼 z, ∑ i, ∑ j, μ j * (𝔼 x, E j z i x) := by
  simp_rw [mul_expect]
  rw [← expect_sum_comm]
  refine expect_congr rfl fun z _ => ?_
  simp only [mul_sum,expect_sum_comm]
  rw [sum_comm]

variable {G I R Ω : Type} [Fintype I] [Fintype Ω] {a : I → G} {h : ℝ} {p : ℕ}
    (s : Stage a h Ω) (f : Ω → ZMod p) (α : ℝ)
    [DecidableEq R] (rank : Cut.Signal s f α → R)
    (ht : 1/288 ≤ Cut.signalTotal s f α) {t : ℝ}
include ht

theorem signal_bound (E : s.Cell → ℝ) (hE : ∀ A, 0 ≤ E A)
    (hm : (∑ A, ((Fintype.card (s.Space A) : ℝ) / Fintype.card Ω) * E A) ≤ t) :
    (∑ j, weight rank (Cut.signalSize s f α) j *
      (𝔼 x : X rank (Cut.signalSize s f α) j, E x.1.val.val)) ≤ 288*t := by
  rw [Cut.signal_regroup s f α rank (fun i => E i.val)]
  let d := fun A : s.Cell => (Fintype.card (s.Space A) : ℝ) / Fintype.card Ω
  have hpos : 0 < Cut.signalTotal s f α := lt_of_lt_of_le (by norm_num) ht
  have h₁ : (∑ i : Cut.Signal s f α, d i.val * E i.val) ≤ t := by
    let u : Cut.Signal s f α ↪ s.Cell := Function.Embedding.subtype _
    have hs := sum_le_sum_of_subset_of_nonneg (subset_univ (univ.map u))
      (f:=fun A => d A * E A) (fun A _ _ => mul_nonneg (by unfold d; positivity) (hE A))
    rw [sum_map] at hs
    exact hs.trans hm
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 288))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have he : density i.val.val = d i.val := by
    have hc : Fintype.card (s.Space i.val) = (points i.val.val).card :=
      Fintype.card_subtype (· ∈ i.val.val)
    rw [density,← hc]
  rw [signalWeight,he,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((div_le_iff₀ hpos).mpr ?_) (hE _)
  rw [mul_right_comm]
  have hd : 0 ≤ d i.val := by unfold d; positivity
  exact le_mul_of_one_le_left hd (by linarith only [ht])

variable {Z : Type} [Fintype Z] {k : ℕ}

theorem signal_bound_mean (E : Z → Fin k → s.Cell → ℝ) (hE : ∀ z i A, 0 ≤ E z i A)
    (hm : (𝔼 z, ∑ i, ∑ A, ((Fintype.card (s.Space A) : ℝ) / Fintype.card Ω) *
      E z i A) ≤ t) :
    (∑ j, weight rank (Cut.signalSize s f α) j *
      (𝔼 z, 𝔼 x : X rank (Cut.signalSize s f α) j, ∑ i, E z i x.1.val.val)) ≤ 288*t := by
  rw [weighted_exchange _ (fun j z i (x : X rank (Cut.signalSize s f α) j) =>
    E z i x.1.val.val)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 288))
  rw [mul_expect]
  refine expect_le_expect fun z _ => ?_
  rw [mul_sum]
  exact sum_le_sum fun i _ => signal_bound s f α rank ht (E z i) (hE z i) le_rfl

theorem signal_bound_slots [Nonempty Z] (E : Z → Fin k → s.Cell → ℝ)
    (hE : ∀ z i A, 0 ≤ E z i A) (ε : ℝ) (b : Z → Fin k → ℝ)
    (hm : ∀ z i, (∑ A, ((Fintype.card (s.Space A) : ℝ) / Fintype.card Ω) *
      E z i A) ≤ ε + 2 * b z i) :
    (∑ j, weight rank (Cut.signalSize s f α) j *
      (𝔼 z, 𝔼 x : X rank (Cut.signalSize s f α) j, ∑ i, E z i x.1.val.val)) ≤
      288 * (k * ε + 2 * (𝔼 z, ∑ i, b z i)) := by
  refine signal_bound_mean s f α rank ht E hE ?_
  have h₁ := expect_le_expect (s:=univ) fun z _ => sum_le_sum (s:=univ) fun i _ => hm z i
  simpa only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← mul_sum,expect_add_distrib,Fintype.expect_const,← mul_expect] using h₁

end LinearTest.Expand.Stage.Cut

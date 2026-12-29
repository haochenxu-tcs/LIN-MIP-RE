import Advance.RankFamily
import Advance.BlockExpand

/-! From the projection improvement estimate to (4.13),
including the greedy selection, its terminal coarea cut, orthogonalization,
and the change of generators. -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup
variable {n J : Type} [Fintype n] [DecidableEq n] [Fintype J] [Nonempty J]
  {S F B R P Q : Matrix n n ℂ} {κ α η : ℝ}

omit [Nonempty J] in
theorem Improved.lower_gap {u : J → unitaryGroup n ℂ}
    (h : Improved u κ α R) {κ' : ℝ} (hle : κ' ≤ κ) :
    Improved u κ' α R := by
  refine ⟨h.1,h.2.1,fun P hp hpr he => ?_⟩
  have hE : normalizedEnergy u P ≤ κ * mass P / 64 :=
    he.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle hp.mass_nonneg)
      (by norm_num))
  obtain ⟨Q,hq,hd,hh⟩ := h.2.2 P hp hpr hE
  exact ⟨Q,hq,(mul_le_mul_of_nonneg_right hle (sq_nonneg _)).trans hd,hh⟩

theorem rank_expanding [Nonempty n] {u : J → unitaryGroup n ℂ}
    (h : Improved u κ α R) (hk : 0 < κ) (hk' : κ ≤ 1) (ha : 0 ≤ α)
    (hp : 0 < η) (hr : η ≤ κ/4096) (he : 9*α ≤ Real.exp (-(η^4)⁻¹)) :
    ∃ (k : ℕ) (P : Fin k → Matrix n n ℂ) (w : J → unitaryGroup n ℂ) (ξ : Fin k → ℝ),
      (∀ i, Projection (P i)) ∧
      (∀ i j, i ≠ j → P i * P j = 0) ∧
      Projection (1-∑ i, P i) ∧
      (1-∑ i, P i).trace.re ≤ 11*η * Fintype.card n ∧
      (∀ j i, Commute (w j).val (P i)) ∧
      defect u w 1 ≤ 27648 * η^2 ∧
      (∀ i, 0 ≤ ξ i) ∧
      (∑ i, ξ i) ≤ (248832 * η^2 + 6*η / (κ/512)^2) * Fintype.card n ∧
      ∀ i, ∀ X, Projection X → P i*X=X → 2*X.rank ≤ (P i).rank →
        (κ/1024)/4 * X.trace.re ≤ boundary w X + ξ i := by
  obtain ⟨k,f,hf,hsize,henergy,hlow,hmin⟩ := rank_family h hk hk' ha hp hr he
  exact ⟨k,corrected_expanding (a:=κ/1024) u hf hsize hp (by linarith only [hr,hk'])
    henergy hlow hk (by positivity) (by linarith only [hk']) hmin⟩

end LinearTest.Internal.Improvement

import Recovery.AlgebraCutEnergy
import Recovery.AlgebraShort

/-! # Finite singular cutoff and simultaneous range editing

An alternative quantitative route to the partial isometry in
Alekseev–Liu–Thom Proposition 3.5. The cutoff is taken on the Gram
matrix after clipping. No integral of spectral projections is required.
-/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {m n J I : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [Fintype J] [Nonempty J] [Fintype I] {a : ℝ}

theorem singular_cut (u : J → unitaryGroup m ℂ) (v : J → unitaryGroup n ℂ)
    (F : Matrix n m ℂ) (ha : 0 < a) :
    ∃ Y : Matrix n m ℂ, Projection (Yᴴ*Y) ∧
      (1-Yᴴ*Y).trace.re ≤ shortfall F + 3*a * Fintype.card m ∧
      a^10 * raw u v Y ≤ (2*a^8+8) * raw u v F + a^12/2 * Fintype.card m := by
  obtain ⟨C,K,hc,hk,hs,he⟩ := clip_contraction F
  have ht := posSemidef_conjTranspose_mul_self C
  obtain ⟨P,L,hp,_,hb,hh,hl,hpl,htr⟩ :=
    support_cut (lazy_channel u) ht hc.le_one (by positivity : 0 < a^2)
  obtain ⟨Y,hy,hY⟩ := restrict_polar hp hh ha
  have hr : ((Cᴴ*C).rank : ℝ) ≤ Fintype.card m :=
    Nat.cast_le.mpr (rank_le_card_width _)
  refine ⟨Y,by rw [hy];exact hp,?_,?_⟩
  · rw [hy,← he]
    exact cutoff_loss hp ht hk hs hl hpl ha
      (htr.trans (mul_le_mul_of_nonneg_left hr (by positivity)))
  · change (a^2)^4 * boundary u P ≤ boundary u (Cᴴ*C) + (a^2)^6/4 * (Cᴴ*C).rank at hb
    have hw := restrict_raw u v hc hp hY ha
    linarith only [mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ a^8),hb,
      gram_raw u v hc,mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ a^12)]

theorem cutoff_and_edit (u : J → unitaryGroup m ℂ) (v : J → unitaryGroup n ℂ)
    (hsize : Fintype.card n ≤ 3 * Fintype.card m)
    (E : I → Matrix n n ℂ) (he : ∀ i, Projection (E i))
    (ho : ∀ i j, i ≠ j → E i * E j = 0) (hu : ∑ i, E i = 1)
    (hv : ∀ j i, Commute (v j).val (E i))
    (F : Matrix n m ℂ) (ha : 0 < a) {t : ℝ} (ht : 1 ≤ t) :
    ∃ Z : Matrix n m ℂ, Projection (Zᴴ*Z) ∧ (∀ i, Commute (Z*Zᴴ) (E i)) ∧
      (1-Zᴴ*Z).trace.re ≤ shortfall F + 3*a * Fintype.card m ∧
      defect u v Z ≤ 2 * Real.exp (4*t) *
        (((2*a^8+8)*defect u v F + a^12/2) / a^10) + 32 / Real.sqrt t := by
  obtain ⟨Y,hy,htr,hw⟩ := singular_cut u v F ha
  obtain ⟨Z,hz,hc,hb⟩ := edit_isometry u v hsize E he ho hu hv Y hy t ht
  refine ⟨Z,by rw [hz];exact hy,hc,by rw [hz];exact htr,hb.trans ?_⟩
  refine add_le_add ?_ le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [le_div_iff₀ (by positivity : 0 < a^10),mul_comm (defect _ _ _),defect_raw,defect_raw]
  rcases (Nat.cast_nonneg (α:=ℝ) (Fintype.card m)).eq_or_lt with h|h
  · rw [← h,div_zero,div_zero,mul_zero,mul_zero,zero_add]
    positivity
  have hm := div_le_div_of_nonneg_right hw h.le
  rwa [add_div,mul_div_cancel_right₀ _ h.ne',mul_div_assoc,mul_div_assoc] at hm

end LinearTest.Internal.Improvement

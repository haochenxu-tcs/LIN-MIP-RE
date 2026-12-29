import Advance.RankPrefix
import Advance.RankTerminal

/-! The finite family for the first two steps of ALT Theorem 4.3. -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup
variable {n J : Type} [Fintype n] [DecidableEq n] [Fintype J] [Nonempty J]
  {S F B R P Q : Matrix n n ℂ} {κ α η : ℝ}

variable [Nonempty n] {u : J → unitaryGroup n ℂ}

theorem rank_family (h : Improved u κ α R) (hk : 0 < κ) (hk' : κ ≤ 1) (ha : 0 ≤ α)
    (hp : 0 < η) (hr : η ≤ κ/4096) (he : 9*α ≤ Real.exp (-(η^4)⁻¹)) :
    ∃ (k : ℕ) (f : ℕ → Matrix n n ℂ) (hf : ∀ i < k+1, Projection (f i)),
      (stack f (k+1)).trace.re ≤ 3 * Fintype.card n ∧
      (∑ i ∈ range (k+1), boundary u (f i)) ≤ Real.exp (-(η^4)⁻¹) * Fintype.card n ∧
      (f 0).trace.re + lowCount (stack_proj hf) η ≤ η * Fintype.card n ∧
      ∀ i : Fin k, ∀ X, Projection X →
        lowProjection (before_pos hf i) (κ/512)*X=X →
        2*X.rank ≤ (f (i.val+1)).rank → κ/1024 * X.trace.re ≤ boundary u X := by
  obtain ⟨k,f,p,hstop⟩ := rank_terminate h hk hk' ha
  have hd : 0 < (Fintype.card n : ℝ) := by positivity
  have h0 : (1-R).trace.re ≤ α * Fintype.card n := (div_le_iff₀ hd).mp h.2.1
  have hη : η ≤ 1/32 := by linarith only [hr,hk']
  have hal : α ≤ η/2 := by
    have ht : η^6 ≤ η := pow_le_of_le_one hp.le (by linarith only [hη]) (by decide)
    linarith only [he,rank_exp_bound hp hη,ht,hp]
  have ht := h0.trans (mul_le_mul_of_nonneg_right hal hd.le)
  have hE : (∑ i ∈ range (k+1), boundary u (f i)) ≤
      Real.exp (-(η^4)⁻¹) * Fintype.card n := by
    linarith only [p.energy,h0,mul_le_mul_of_nonneg_left p.budget ha,
      mul_le_mul_of_nonneg_right he hd.le]
  refine ⟨k,f,p.proj,?_,hE,?_,?_⟩
  · linarith only [p.budget,ht,mul_le_mul_of_nonneg_right hη hd.le,hd]
  · rw [p.base]
    linarith only [ht,rank_terminal p.proj hp hr hk' hE hstop]
  · intro i X hx hb hm
    rw [div_mul_eq_mul_div]
    exact p.gap i X hx hb hm

end LinearTest.Internal.Improvement

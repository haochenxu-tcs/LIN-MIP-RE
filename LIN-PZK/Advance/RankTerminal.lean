import Advance.RankCandidate

/-! A single shifted resolvent coarea estimate at the stopping time.
The bound is independent of both the length and the dimension. -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup
variable {n J : Type} [Fintype n] [DecidableEq n] [Fintype J] [Nonempty J]
  {S F B R P Q : Matrix n n ℂ} {κ α η : ℝ}

variable {k : ℕ} {f : ℕ → Matrix n n ℂ} {u : J → unitaryGroup n ℂ}

theorem rank_inverse_energy (hf : ∀ i < k, Projection (f i))
    (u : J → unitaryGroup n ℂ) :
    boundary u ((1+stack f k)⁻¹) ≤ 34 * ∑ i ∈ range k, boundary u (f i) := by
  have ht (Y : Matrix n n ℂ) : ‖bracket Y ((1+stack f k)⁻¹)‖^2 ≤
      34 * ∑ i ∈ range k, ‖bracket Y (f i)‖^2 := by
    obtain ⟨hl,h⟩ := resolvent_partial (by norm_num : (0:ℝ) < 1) le_rfl f Y k hf
    have hc := sum_nonneg (s:=range k) (fun i _ =>
      cutSq_pos (f i) (bracket Y (resolventArg 1 f i)⁻¹))
    let A := resolventArg 1 f k
    have he : A = 1+stack f k := by simp [A,resolventArg,stack]
    have hb : A⁻¹ * bracket Y A * A⁻¹ = -bracket Y A⁻¹ := by
      change Lower 1 A at hl
      unfold bracket
      rw [Matrix.mul_sub,← Matrix.mul_assoc A⁻¹ A Y,hl.left,Matrix.one_mul,Matrix.sub_mul,
        Matrix.mul_assoc,Matrix.mul_assoc,hl.right,Matrix.mul_one,neg_sub]
    have hd : (A⁻¹ - A⁻¹*A⁻¹).PosSemidef := by simpa [A] using hl.squares
    have hh := quad_mono (psd_sq hl.invpos) (psd_sq hl.invpos) hd hd (bracket Y A)
    have hq := quad_factor A⁻¹ A⁻¹ (bracket Y A)
    rw [show (A⁻¹)ᴴ=A⁻¹ from hl.herm,hb,norm_neg] at hq
    rw [← he,← hq]
    refine hh.trans ?_
    change potential Y (resolventArg 1 f k) ≤ _
    linarith only [h,hc]
  simp only [boundary_raw,raw,← sum_div,← mul_div_assoc]
  rw [sum_comm (s:=range k),Finset.mul_sum]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (sum_le_sum fun j _ => ht (u j).val) (Nat.cast_nonneg _)) (by norm_num)

private theorem rank_inv_scalar {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ η)
    (hp : 0 < η) (hr : η ≤ κ/4096) (hk : κ ≤ 1) :
    2*η < (1+x)⁻¹ - (1+κ/512)⁻¹ := by
  have hκ : 0 ≤ κ/512 := by linarith only [hp,hr]
  have h1 : 1-x ≤ (1+x)⁻¹ := by
    rw [← one_div,le_div_iff₀ (by positivity)]
    linarith only [sq_nonneg x]
  have h2 : (1+κ/512)⁻¹ ≤ 1-κ/1024 := by
    rw [← one_div,div_le_iff₀ (by positivity)]
    linarith only [mul_nonneg hκ (show 0 ≤ 1-κ/512 by linarith only [hk])]
  linarith only [hp,hr,hx',h1,h2]

theorem rank_cutoff (hs : S.PosSemidef) (u : J → unitaryGroup n ℂ)
    (hp : 0 < η) (hr : η ≤ κ/4096) (hk : κ ≤ 1) :
    ∃ Q, Projection Q ∧ lowProjection hs (κ/512) * Q = Q ∧
      (lowCount hs η : ℝ) ≤ Q.trace.re ∧
      η^4 * boundary u Q ≤ boundary u (1+S)⁻¹ + η^6/4 * Fintype.card n := by
  let U := hs.isHermitian.eigenvectorUnitary
  let x := hs.isHermitian.eigenvalues
  let t := fun i => (1+x i)⁻¹
  let c := (1+κ/512)⁻¹
  have he : S = diagOp U x := hs.isHermitian.spectral_theorem
  have hx : ∀ i, 0 ≤ x i := hs.eigenvalues_nonneg
  have hl : Lower 1 (1+S) := ⟨zero_lt_one,by simpa using hs⟩
  have hi : (1+S)⁻¹ = diagOp U t := by
    have h1 : (1+S) * diagOp U t = 1 := by
      rw [he,← diag_one U,diag_add,diag_mul]
      apply congrArg (diagOp U)
      funext i
      exact mul_inv_cancel₀ (show (1:ℝ)+x i ≠ 0 from (by have := hx i;positivity))
    calc
      _ = (1+S)⁻¹ * ((1+S) * diagOp U t) := by rw [h1,Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc,hl.left,Matrix.one_mul]
  have hu := lazy_channel u
  obtain ⟨T,hT,hT',hw⟩ := support_bound (weight_nonneg U hu) (weight_symm U hu)
    (weight_row U hu) (fun i => t i - c) hp
  have hsub : T ⊆ univ.filter (fun i => x i ≤ κ/512) := by
    intro i hi'
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    by_contra! h'
    have hk' : 0 < 1+κ/512 := by linarith only [hr,hp]
    have hh := one_div_le_one_div_of_le hk' (add_le_add_left h'.le 1)
    rw [one_div,one_div] at hh
    have h := hT i hi'
    unfold t c at h
    linarith only [hh,h,hp]
  have hsup : univ.filter (fun i => x i ≤ η) ⊆ T := by
    intro i hi'
    by_cases hh : i ∈ T
    · exact hh
    exact False.elim ((not_le.mpr (rank_inv_scalar (hx i) (mem_filter.mp hi').2 hp hr hk)) (hT' i hh))
  have hq := cut_projection U T
  refine ⟨cutProj U T,hq,hq.reverse (low_projection hs _) (cut_sub U hsub),?_,?_⟩
  · rw [hq.trace_rank,cut_rank]
    exact_mod_cast card_le_card hsup
  · rw [boundary,boundary,channel_energy hu U (ind T) hq.pos.isHermitian (diag_cut U T),
      channel_energy hu U t hl.invpos.isHermitian hi]
    have hc : form (weight U (lazyMatrix u)) (fun i => t i-c) =
        form (weight U (lazyMatrix u)) t := by
      simp only [form,sub_sub_sub_cancel_right]
    rw [hc] at hw
    exact hw.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (card_le_univ _)) (by positivity)))


theorem rank_exp_bound (hp : 0 < η) (hη : η ≤ 1/32) :
    34 * Real.exp (-(η^4)⁻¹) ≤ η^6/4 := by
  have ht : 1 ≤ (2 * η^4) * Real.exp ((η^4)⁻¹/2) := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((η^4)⁻¹/2))
      (by positivity : 0 ≤ 2 * η^4)
    have he : 2 * η^4 * ((η^4)⁻¹/2+1) = 1+2*η^4 := by field_simp;ring
    rw [he] at h
    exact le_trans (le_add_of_nonneg_right (by positivity)) h
  have hu := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) ht 2
  rw [one_pow,mul_pow,pow_two (Real.exp _),← Real.exp_add,add_halves] at hu
  have he : Real.exp (-(η^4)⁻¹) ≤ (2 * η^4)^2 := by
    rw [Real.exp_neg,← one_div,div_le_iff₀ (Real.exp_pos _)]
    exact hu
  linarith only [he,pow_nonneg hp.le 6,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hη 2)
    (pow_nonneg hp.le 6)]

theorem rank_terminal (hf : ∀ i < k, Projection (f i))
    (hp : 0 < η) (hr : η ≤ κ/4096) (hk : κ ≤ 1)
    (he : (∑ i ∈ range k, boundary u (f i)) ≤ Real.exp (-(η^4)⁻¹) * Fintype.card n)
    (hstop : ¬ ∃ P, RankCandidate u κ (lowProjection (stack_proj hf) (κ/512)) P) :
    (lowCount (stack_proj hf) η : ℝ) ≤ η/2 * Fintype.card n := by
  obtain ⟨Q,hq,hb,hl,he'⟩ := rank_cutoff (stack_proj hf) u hp hr hk
  have hn : κ * Q.trace.re / 1024 ≤ boundary u Q := by
    by_cases hz : Q=0
    · rw [hz,trace_zero,Complex.zero_re,mul_zero,zero_div]
      exact boundary_pos _ _
    by_contra! hh
    exact hstop ⟨Q,hq,hz,hb,hh.le⟩
  have hη : η ≤ 1/32 := by linarith only [hr,hk]
  have hE := rank_inverse_energy hf u
  have hW : η^4 * boundary u Q ≤ η^6/2 * Fintype.card n := by
    linarith only [hE,he,he',mul_le_mul_of_nonneg_right (rank_exp_bound hp hη)
      (Nat.cast_nonneg (α:=ℝ) (Fintype.card n))]
  have hn' : η * Q.trace.re ≤ boundary u Q := by
    linarith only [hn,mul_le_mul_of_nonneg_right (show η ≤ κ/1024 by
      linarith only [hr,hp]) hq.tr_nonneg]
  refine hl.trans ?_
  apply (mul_le_mul_iff_of_pos_left (pow_pos hp 5)).mp
  linarith only [hW,mul_le_mul_of_nonneg_left hn' (pow_nonneg hp.le 4)]

end LinearTest.Internal.Improvement

import Recovery.AlgebraLayer
import Recovery.AlgebraProjection
import LinearTest.Cheeger
import LinearTest.CheegerWeights

/-! # Spectral rounding in an arbitrary incoming basis

The projection against which we measure the distance need not commute
with the rounded matrix. Its diagonal weights in the spectral basis
are numbers in [0,1], not necessarily zero or one. -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}

private theorem weighted_trace (U : unitaryGroup n ℂ) (t : n → ℝ)
    (H : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    let X := spectral U (fun i => (t i : ℂ))
    (X * H X).trace.re = ∑ i, t i * (∑ j, weight U H i j * t j) := by
  intro X
  simp only [X,spectral_sum,map_sum,map_smul,Matrix.sum_mul,Matrix.mul_sum,
    Matrix.smul_mul,Matrix.mul_smul,trace_sum,trace_smul,Complex.re_sum,
    smul_eq_mul,weight,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem channel_energy (hh : Channel H) (U : unitaryGroup n ℂ) (t : n → ℝ)
    {X : Matrix n n ℂ} (hx : X.IsHermitian)
    (he : X = spectral U (fun i => (t i : ℂ))) :
    Cheeger.energy H X = form (weight U H) t := by
  rw [Cheeger.energy,hx.eq,Matrix.mul_sub,trace_sub,Complex.sub_re,he,
    spectral_mul,spectral_trace,Complex.re_sum,weighted_trace,form,
    scalar_energy (weight_symm U hh) (weight_row U hh)]
  simp only [mul_sub,sum_sub_distrib,← Complex.ofReal_mul,Complex.ofReal_re]

def err (x b : ℝ) := x^2 * (1-b) + (1-x)^2 * b

theorem spectral_distance (U : unitaryGroup n ℂ) (t : n → ℝ)
    {X P : Matrix n n ℂ} (hx : X.IsHermitian)
    (he : X = spectral U (fun i => (t i : ℂ))) (hp : Projection P) :
    ‖X-P‖^2 = ∑ i, err (t i) (atom U i * P).trace.re := by
  have h0 : ∑ i, (atom U i * P).trace.re = P.trace.re := by
    rw [← Complex.re_sum,← trace_sum,← Matrix.sum_mul,atom_all,Matrix.one_mul]
  have h1 : (X*P).trace.re = ∑ i, t i * (atom U i * P).trace.re := by
    simp only [he,spectral_sum,Matrix.sum_mul,Matrix.smul_mul,trace_sum,
      trace_smul,Complex.re_sum,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero]
  have h2 : (X*X).trace.re = ∑ i, t i ^ 2 := by
    rw [he,spectral_mul,spectral_trace,Complex.re_sum]
    simp only [← Complex.ofReal_mul,Complex.ofReal_re,sq]
  rw [HS.sq_trace,conjTranspose_sub,hx.eq,hp.herm,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.mul_sub,hp.square,trace_sub,trace_sub,trace_sub,trace_mul_comm P X,
    Complex.sub_re,Complex.sub_re,Complex.sub_re,h2,h1,← h0]
  simp only [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold err
  ring

theorem pointwise_distance (t : n → ℝ) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1)
    {i : n} {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) :
    err (ind (roundSet t s) i) b ≤ 9 * err (t i) b := by
  have hn : 0 ≤ 1-b := sub_nonneg.mpr hb'
  simp only [ind,roundSet,mem_filter,mem_univ,true_and]
  unfold err
  split
  next hi =>
    have he : 1 ≤ 9 * t i ^ 2 := by nlinarith [clip_left (hs.trans_le hi)]
    linarith only [mul_le_mul_of_nonneg_right he hn,mul_nonneg (sq_nonneg (1-t i)) hb]
  next hi =>
    have he : 1 ≤ 9 * (1-t i)^2 := by
      nlinarith [clip_right ((lt_of_not_ge hi).trans_le hs')]
    linarith only [mul_le_mul_of_nonneg_right he hb,mul_nonneg (sq_nonneg (t i)) hn]

theorem round_projection (hh : Channel H)
    {X P : Matrix n n ℂ} (hx : X.PosSemidef) (hp : Projection P)
    {α : ℝ} (ha : 0 < α) :
    ∃ Q, Projection Q ∧ ‖Q-P‖^2 ≤ 9 * ‖X-P‖^2 ∧
      α * Cheeger.energy H Q ≤ 36 * Cheeger.energy H X + α^2/4 * X.trace.re := by
  let U := hx.isHermitian.eigenvectorUnitary
  let t := hx.isHermitian.eigenvalues
  have he : X = spectral U (fun i => (t i : ℂ)) := hx.isHermitian.spectral_theorem
  have ht : ∀ i, 0 ≤ t i := hx.eigenvalues_nonneg
  obtain ⟨s,hs,hs',hw⟩ := layer_bound (weight_nonneg U hh) (weight_symm U hh)
    (weight_row U hh) ht ha
  let S := roundSet t s
  have hq : cutProj U S = spectral U (fun i => (ind S i : ℂ)) := by
    apply congrArg (spectral U)
    funext i
    by_cases hi : i ∈ S <;> simp [ind,hi]
  refine ⟨cutProj U S,⟨(cut_herm U S).eq,cut_sq U S⟩,?_,?_⟩
  · rw [spectral_distance U _ (cut_herm U S) hq hp,
      spectral_distance U _ hx.isHermitian he hp,Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    have hi : Projection (atom U i) := ⟨atom_herm U i,cut_sq U {i}⟩
    have hu := hp.overlap_le hi
    rw [trace_mul_comm,atom_trace,Complex.one_re] at hu
    exact pointwise_distance t hs hs' (by rw [hi.overlap hp];exact sq_nonneg _) hu
  · rw [channel_energy hh U _ (cut_herm U S) hq,channel_energy hh U _ hx.isHermitian he]
    have hv : X.trace.re = ∑ i, t i := by
      rw [he,spectral_trace,Complex.re_sum]
      simp only [Complex.ofReal_re]
    rw [hv]
    exact hw

end LinearTest.Internal.Improvement

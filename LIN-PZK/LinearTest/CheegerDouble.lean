import LinearTest.CheegerComplex
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Symmetric conjugation channels (P L.1, E F.1)
Averaging each conjugation along with its inverse produces the
self-adjoint channel used in the corner estimate.
-/

noncomputable section
namespace LinearTest.Cheeger
open Matrix Finset
open scoped Matrix ComplexOrder BigOperators
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq n]

private def pairConj (U : unitaryGroup n ℂ) (x : Matrix n n ℂ) : Matrix n n ℂ :=
  U.val * x * U.valᴴ + U.valᴴ * x * U.val

def doubled (V : ι → unitaryGroup n ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun x := (1/2 : ℝ) • (𝔼 i, pairConj (V i) x)
  map_add' x y := by
    have he (i) : pairConj (V i) (x + y) = pairConj (V i) x + pairConj (V i) y := by
      simp only [pairConj,Matrix.mul_add,Matrix.add_mul]
      abel
    simp only [he,expect_add_distrib,smul_add]
  map_smul' a x := by
    have he (i) : pairConj (V i) (a • x) = a • pairConj (V i) x := by
      simp only [pairConj,Matrix.mul_smul,Matrix.smul_mul,smul_add]
    simp only [he, ← smul_expect,RingHom.id_apply]
    exact smul_comm _ _ _

theorem doubled_apply (V : ι → unitaryGroup n ℂ) (x : Matrix n n ℂ) :
    doubled V x = (1/2 : ℝ) •
      (𝔼 i, ((V i).val * x * (V i).valᴴ + (V i).valᴴ * x * (V i).val)) := rfl

omit [DecidableEq n] in
private theorem psd_scale {x : Matrix n n ℂ} (hx : x.PosSemidef)
    {a : ℝ} (ha : 0 ≤ a) : (a • x).PosSemidef := by
  constructor
  · rw [Matrix.IsHermitian,conjTranspose_smul,star_trivial,hx.isHermitian.eq]
  · intro v
    rw [smul_mulVec_assoc,dotProduct_smul,Complex.real_smul]
    exact mul_nonneg (Complex.zero_le_real.mpr ha) (hx.2 v)

omit [DecidableEq n] in
private theorem psd_expect (x : ι → Matrix n n ℂ) (hx : ∀ i, (x i).PosSemidef) :
    (𝔼 i, x i).PosSemidef := by
  classical
  unfold Finset.expect
  rw [← NNRat.cast_smul_eq_nnqsmul ℝ]
  apply psd_scale _ (by positivity)
  suffices ∀ s : Finset ι, (∑ i ∈ s, x i).PosSemidef from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact PosSemidef.zero
  | @insert i s hi ih => rw [sum_insert hi]; exact (hx i).add ih

private theorem pair_one (U : unitaryGroup n ℂ) :
    pairConj U 1 = (1 : Matrix n n ℂ) + 1 := by
  have hh : U.valᴴ * U.val = 1 := U.property.1
  have hh' : U.val * U.valᴴ = 1 := U.property.2
  rw [pairConj,Matrix.mul_one,Matrix.mul_one,hh,hh']

private theorem pair_trace (U : unitaryGroup n ℂ) (x : Matrix n n ℂ) :
    (pairConj U x).trace = x.trace + x.trace := by
  have hh : U.valᴴ * U.val = 1 := U.property.1
  have hh' : U.val * U.valᴴ = 1 := U.property.2
  rw [pairConj,trace_add,trace_mul_comm,← Matrix.mul_assoc,hh,Matrix.one_mul,
    trace_mul_comm,← Matrix.mul_assoc,hh',Matrix.one_mul]

private theorem pair_adjoint (U : unitaryGroup n ℂ) (x y : Matrix n n ℂ) :
    (xᴴ * pairConj U y).trace = ((pairConj U x)ᴴ * y).trace := by
  rw [pairConj,pairConj,Matrix.mul_add,trace_add,conjTranspose_add,Matrix.add_mul,trace_add,
    conjTranspose_mul,conjTranspose_mul,conjTranspose_mul,conjTranspose_mul,
    conjTranspose_conjTranspose,add_comm]
  congr 1
  · simp only [Matrix.mul_assoc]
    rw [trace_mul_comm U.val]
    simp only [Matrix.mul_assoc]
  · simp only [Matrix.mul_assoc]
    rw [trace_mul_comm U.valᴴ]
    simp only [Matrix.mul_assoc]

omit [DecidableEq n] in
private theorem trace_expect (x : ι → Matrix n n ℂ) :
    (𝔼 i, x i).trace = 𝔼 i, (x i).trace := by
  rw [expect, trace_smul,trace_sum,expect]

omit [Fintype n] [DecidableEq n] in
private theorem star_expect (x : ι → Matrix n n ℂ) :
    (𝔼 i, x i)ᴴ = 𝔼 i, (x i)ᴴ := by
  rw [expect,conjTranspose_smul,star_trivial,conjTranspose_sum,expect]

variable [Nonempty ι]

theorem doubled_channel (V : ι → unitaryGroup n ℂ) : Channel (doubled V) := by
  constructor
  · intro x hx
    apply psd_scale (psd_expect (fun i => pairConj (V i) x) ?_) (by norm_num : (0:ℝ) ≤ 1/2)
    exact fun i => (hx.mul_mul_conjTranspose_same (V i).val).add
      (hx.conjTranspose_mul_mul_same (V i).val)
  · change (1/2 : ℝ) • (𝔼 i, pairConj (V i) 1) = _
    simp only [pair_one,Fintype.expect_const,← two_smul ℝ,smul_smul]
    norm_num
  · intro x
    change ((1/2 : ℝ) • (𝔼 i, pairConj (V i) x)).trace = _
    simp only [trace_smul,trace_expect,pair_trace,Fintype.expect_const,← two_smul ℝ,smul_smul]
    norm_num
  · intro x y
    change (xᴴ * ((1/2 : ℝ) • (𝔼 i, pairConj (V i) y))).trace =
      (((1/2 : ℝ) • (𝔼 i, pairConj (V i) x))ᴴ * y).trace
    simp only [conjTranspose_smul,star_trivial,star_expect,Matrix.mul_smul,Matrix.smul_mul,
      trace_smul,mul_expect,expect_mul,trace_expect,pair_adjoint]

private theorem pair_energy (U : unitaryGroup n ℂ) (x : Matrix n n ℂ) :
    ‖U.val * x - x * U.val‖^2 =
      2 * (xᴴ * x).trace.re - (xᴴ * pairConj U x).trace.re := by
  have h₁ : ((U.val * x)ᴴ * (x * U.val)).trace = (xᴴ * (U.valᴴ * x * U.val)).trace := by
    simp only [conjTranspose_mul,Matrix.mul_assoc]
  have h₂ : ((x * U.val)ᴴ * (U.val * x)).trace = (xᴴ * (U.val * x * U.valᴴ)).trace := by
    rw [conjTranspose_mul,Matrix.mul_assoc,trace_mul_comm U.valᴴ]
    simp only [Matrix.mul_assoc]
  rw [HS.sq_trace,conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
    trace_sub,trace_sub,trace_sub,h₁,h₂,Complex.sub_re,Complex.sub_re,Complex.sub_re,
    ← HS.sq_trace,← HS.sq_trace,HS.left,HS.right,HS.sq_trace,pairConj,Matrix.mul_add,trace_add,
    Complex.add_re]
  ring

omit [Nonempty ι] in
private theorem re_expect (x : ι → ℂ) : (𝔼 i, x i).re = 𝔼 i, (x i).re := by
  rw [expect,Complex.smul_re,Complex.re_sum,expect]

theorem doubled_energy (V : ι → unitaryGroup n ℂ) (x : Matrix n n ℂ) :
    energy (doubled V) x = (𝔼 i, ‖(V i).val * x - x * (V i).val‖^2) / 2 := by

  rw [energy,Matrix.mul_sub,trace_sub,Complex.sub_re]
  change _ - (xᴴ * ((1/2:ℝ) • (𝔼 i, pairConj (V i) x))).trace.re = _
  rw [Matrix.mul_smul,mul_expect]
  simp only [pair_energy,expect_sub_distrib,Fintype.expect_const,
    trace_smul,trace_expect,Complex.smul_re,smul_eq_mul,re_expect]
  ring

end LinearTest.Cheeger

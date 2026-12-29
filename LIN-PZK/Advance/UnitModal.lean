import Advance.UnitShift
import Mathlib.Tactic.Linarith

/-! Rounding an arbitrary element of a shift span to the modal label.
The coefficient bound is exact, with no multiplicative loss. -/
noncomputable section
namespace LinearTest.Path
open Matrix Finset Equiv
open scoped Matrix Classical
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
variable {X Z A : Type} [Fintype X] [Fintype Z] [Fintype A]


theorem shift_distance (s : A → X → Z) (hs : ∀ x, Function.Injective (fun a => s a x))
    (f : X → Z) (c : A → ℂ) :
    ‖pointColumns f - shiftCombination s c‖^2 =
      Fintype.card X + ∑ a, (‖c a‖^2 * Fintype.card X - 2 * (c a).re * agreements f (s a)) := by
  let V := pointColumns f
  let M := shiftCombination s c
  have hv : (Vᴴ*V).trace.re = Fintype.card X := by
    rw [show V = pointColumns f from rfl,pointColumns_trace,agreements_self,Complex.ofReal_re]
  have hm : (Mᴴ*M).trace.re = ∑ a, ‖c a‖^2 * Fintype.card X := by
    rw [← HS.sq_trace];exact shift_sq_norm s hs c
  have hp : (Mᴴ*V).trace.re=(Vᴴ*M).trace.re := by
    rw [← Complex.conj_re (Mᴴ*V).trace,← Complex.star_def,← trace_conjTranspose,
      conjTranspose_mul,conjTranspose_conjTranspose]
  have hc : (Vᴴ*M).trace.re = ∑ a, (c a).re * agreements f (s a) := by
    unfold V M
    rw [shiftCoefficient,Complex.re_sum]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  change ‖V-M‖^2 = _
  rw [HS.sq_trace,conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
    trace_sub,trace_sub,trace_sub,Complex.sub_re,Complex.sub_re,Complex.sub_re,hv,hm,hp,hc,
    sum_sub_distrib]
  simp only [mul_assoc,← Finset.mul_sum]
  ring

private theorem modal_scalar (z : ℂ) {N t m : ℝ} (ht : 0 ≤ t) (hm : t ≤ m) :
    0 ≤ N * (‖z‖^2 * N - 2*z.re*t) + m*t := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  linarith only [sq_nonneg (N*z.re - t),sq_nonneg (N*z.im),mul_le_mul_of_nonneg_right hm ht]

theorem modal_bound (s : A → X → Z) (hs : ∀ x, Function.Injective (fun a => s a x))
    (f : X → Z) (c : A → ℂ) (a : A)
    (hm : ∀ b, agreements f (s b) ≤ agreements f (s a)) :
    ((univ.filter fun x => f x ≠ s a x).card : ℝ) ≤ ‖pointColumns f-shiftCombination s c‖^2 := by
  let N := (Fintype.card X : ℝ)
  let m := agreements f (s a)
  have hn : 0 ≤ N := Nat.cast_nonneg _
  have hp : 0 ≤ m := agreements_nonneg _ _
  have hh : m + ((univ.filter fun x => f x ≠ s a x).card : ℝ) = N :=
    agreements_disagreement _ _
  rcases hn.eq_or_lt with hz|hN
  · linarith only [hp,hh,hz,sq_nonneg ‖pointColumns f-shiftCombination s c‖]
  have h := sum_nonneg (s:=univ) (fun b _ =>
    modal_scalar (c b) (N:=N) (agreements_nonneg _ _) (hm b))
  rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at h
  have hl := mul_le_mul_of_nonneg_left (agreements_sum s f hs) hp
  rw [shift_distance s hs]
  apply (mul_le_mul_iff_of_pos_left hN).mp
  unfold m N at *
  linarith only [h,hl,congrArg (fun z : ℝ => (Fintype.card X : ℝ)*z) hh]

theorem modal_label [Nonempty A] (s : A → X → Z)
    (hs : ∀ x, Function.Injective (fun a => s a x)) (f : X → Z) :
    ∃ a, (∀ b, agreements f (s b) ≤ agreements f (s a)) ∧
      ∀ c : A → ℂ, ((univ.filter fun x => f x ≠ s a x).card : ℝ) ≤
        ‖pointColumns f-shiftCombination s c‖^2 := by
  obtain ⟨a,_,ha⟩ := exists_max_image univ (fun b => agreements f (s b)) univ_nonempty
  exact ⟨a,fun b => ha b (mem_univ _),fun c => modal_bound s hs f c a
    (fun b => ha b (mem_univ _))⟩

end LinearTest.Path

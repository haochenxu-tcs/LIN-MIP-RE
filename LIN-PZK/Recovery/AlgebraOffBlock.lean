import Recovery.AlgebraTilt

/-! # Selecting a reweighting whose range has small off-block mass

This is the off-block distance estimate, a part of Lemma 3.4.
It concerns the range projection itself, before editing any partial
isometry or estimating the cost of that edit. -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset
open scoped Matrix
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {n m I : Type} [Fintype n] [DecidableEq n] [Fintype m] [Fintype I] [DecidableEq I]

def compress (E : I → Matrix n n ℂ) (P : Matrix n n ℂ) := ∑ i, E i * P * E i

theorem leakage_eq (E : I → Matrix n n ℂ) (he : ∀ i, Projection (E i))
    (ho : ∀ i j, i ≠ j → E i * E j = 0) (hu : ∑ i, E i = 1)
    {P : Matrix n n ℂ} (hp : Projection P) :
    (∑ i, leakage (E i) P) = ‖P - compress E P‖^2 := by
  let A := compress E P
  have ha : Aᴴ = A := by
    unfold A compress
    rw [conjTranspose_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [conjTranspose_mul,conjTranspose_mul,(he i).herm,hp.herm,Matrix.mul_assoc]
  have h1 (i : I) : A * E i = E i*P*E i := by
    unfold A compress
    rw [Matrix.sum_mul,sum_eq_single i]
    · rw [Matrix.mul_assoc,(he i).square]
    · intro j _ h
      rw [Matrix.mul_assoc,ho j i h,Matrix.mul_zero]
    · exact fun h => False.elim (h (mem_univ _))
  have h2 : (A*A).trace = (A*P).trace := by
    calc
      _ = ∑ i, (A * (E i*P*E i)).trace := by rw [← trace_sum,← Matrix.mul_sum];rfl
      _ = ∑ i, (E i * P * E i * P).trace := by
        refine sum_congr rfl fun i _ => ?_
        rw [← Matrix.mul_assoc,← Matrix.mul_assoc,h1,trace_mul_comm _ (E i)]
        simp only [← Matrix.mul_assoc,(he i).square]
      _ = _ := by rw [← trace_sum,← Matrix.sum_mul];rfl
  have h3 : (∑ i, (E i*P).trace.re) = P.trace.re := by
    rw [← Complex.re_sum,← trace_sum,← Matrix.sum_mul,hu,Matrix.one_mul]
  have h4 : (∑ i, (E i*P*E i*P).trace.re) = (A*P).trace.re := by
    rw [← Complex.re_sum,← trace_sum,← Matrix.sum_mul];rfl
  change _ = ‖P-A‖^2
  unfold leakage
  rw [sum_sub_distrib,h3,h4,HS.sq_trace,conjTranspose_sub,hp.herm,ha,Matrix.sub_mul,
    Matrix.mul_sub,Matrix.mul_sub,hp.square,trace_sub,trace_sub,trace_sub,
    trace_mul_comm P A,h2,sub_self,sub_zero,Complex.sub_re]

theorem choose_off_block (E : I → Matrix n n ℂ) (he : ∀ i, Projection (E i))
    (ho : ∀ i j, i ≠ j → E i * E j = 0) (hu : ∑ i, E i = 1)
    (Y : Matrix n m ℂ) (b : ℕ) :
    ∃ (a : I → Fin (b+1)) (P : Matrix n n ℂ), Projection P ∧
    P * (tilt E a * Y) = tilt E a * Y ∧ (∃ Z : Matrix m n ℂ, tilt E a * Y * Z = P) ∧
    (3 * ((b:ℝ)+1)) * ‖P-compress E P‖^2 ≤ 7 * Fintype.card n := by
  obtain ⟨a,P,hp,hy,hz,h⟩ := choose_tilt E he ho hu Y b
  rw [leakage_eq E he ho hu hp] at h
  exact ⟨a,P,hp,hy,hz,h⟩

end LinearTest.Internal.Improvement

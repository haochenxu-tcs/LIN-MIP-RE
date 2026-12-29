import Advance.LineLift
import Advance.LineMassErr

/-! # Exact global Frobenius cost of replacing all matched blocks -/
noncomputable section
namespace LinearTest.Path
open Matrix Finset Equiv Center PanelRepair
open scoped Matrix Classical BigOperators
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 4096

variable {I Z : Type} [Fintype I] [Fintype Z]
    {X Y : I → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    {e : ∀ i, X i ↪ Z} {f : ∀ i, Y i ↪ Z}

theorem ambient_norm (hf : Halo.Separate f) (e : ∀ i, X i ↪ Z)
    (W : ∀ i, Matrix (Y i) (X i) ℂ) :
    ‖ambientBlocks e f W‖^2 = ∑ i, ‖W i‖^2 := by
  simp only [ambientBlocks,Matrix.mul_assoc]
  rw [sum_columns_norm hf]
  simp only [rows_norm]

theorem ambient_trace (e : ∀ i, X i ↪ Z) (f : ∀ i, Y i ↪ Z) (U : Perm Z)
    (W : ∀ i, Matrix (Y i) (X i) ℂ) :
    ((ambientBlocks e f W)ᴴ * pointColumns U).trace.re =
      ∑ i, ((W i)ᴴ * matchedBlock (e i) (f i) U).trace.re := by
  simp only [ambientBlocks,conjTranspose_sum,Matrix.sum_mul,trace_sum,Complex.re_sum,matched_trace]

theorem ambient_error (hf : Halo.Separate f) (e : ∀ i, X i ↪ Z) (U : Perm Z)
    (W : ∀ i, Matrix (Y i) (X i) ℂ) :
    ‖ambientBlocks e f W - pointColumns U‖^2 =
      (Fintype.card Z : ℝ) + ∑ i, (‖W i - matchedBlock (e i) (f i) U‖^2 -
        ‖matchedBlock (e i) (f i) U‖^2) := by
  have hv : ‖pointColumns U‖^2 = Fintype.card Z := by
    rw [HS.sq_trace,pointColumns_trace,agreements_self,Complex.ofReal_re]
  rw [matrix_sub_sq,hv,ambient_norm hf,ambient_trace]
  simp only [matrix_sub_sq,sum_sub_distrib,sum_add_distrib,← Finset.mul_sum]
  ring

theorem ambient_cost (hf : Halo.Separate f) (e : ∀ i, X i ↪ Z) (U : Perm Z)
    (W : ∀ i, Matrix (Y i) (X i) ℂ) (δ : I → ℝ)
    (hw : ∀ i, ‖W i - matchedBlock (e i) (f i) U‖^2 ≤ 2*δ i*Fintype.card (X i))
    (hm : ∀ i, (Fintype.card (X i) : ℝ) - ‖matchedBlock (e i) (f i) U‖^2 ≤
      δ i*Fintype.card (X i)) :
    ‖ambientBlocks e f W - pointColumns U‖^2 ≤
      (Fintype.card Z : ℝ) - (∑ i, (Fintype.card (X i) : ℝ)) +
      3 * ∑ i, δ i * Fintype.card (X i) := by
  rw [ambient_error hf,sub_add_eq_add_sub,add_sub_assoc,Finset.mul_sum,← sum_sub_distrib]
  refine add_le_add le_rfl (sum_le_sum fun i _ => ?_)
  linarith only [hw i,hm i]

end LinearTest.Path

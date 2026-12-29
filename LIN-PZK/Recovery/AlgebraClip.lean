import Recovery.AlgebraIsometry

/-! # Nearest contraction and the spectral coverage defect -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

structure Clipped (F C : Matrix n m ℂ) : Prop where
  le_one : (1-Cᴴ*C).PosSemidef
  normal : ∃ D : Matrix m m ℂ, D.PosSemidef ∧ (Cᴴ*C)*D=D ∧ F=C+C*D

def shortfall (F : Matrix n m ℂ) := deficiency (posSemidef_conjTranspose_mul_self F)

theorem clip_contraction (F : Matrix n m ℂ) :
    ∃ (C : Matrix n m ℂ) (K : Matrix m m ℂ), Clipped F C ∧ Kᴴ=K ∧ K*K=Cᴴ*C ∧
      ((1-K)*(1-K)).trace.re = shortfall F := by
  have ht := posSemidef_conjTranspose_mul_self F
  let U := ht.isHermitian.eigenvectorUnitary
  let t := ht.isHermitian.eigenvalues
  let s := fun i => Real.sqrt (t i)
  let p := fun i => max 1 (s i)
  let k := fun i => min 1 (s i)
  let H := diagOp U (fun i => (p i)⁻¹)
  let D := diagOp U (fun i => p i - 1)
  let K := diagOp U k
  have he : Fᴴ*F=diagOp U t := ht.isHermitian.spectral_theorem
  have hs (i) : s i ^ 2 = t i := Real.sq_sqrt (ht.eigenvalues_nonneg i)
  have hp (i) : 0 < p i := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hh : Hᴴ=H := (diag_pos U (t:=fun i => (p i)⁻¹)
    (fun i => inv_nonneg.mpr (hp i).le)).isHermitian.eq
  have hd : D.PosSemidef := diag_pos U fun i => sub_nonneg.mpr (le_max_left _ _)
  have hk : K.PosSemidef := diag_pos U fun i => le_min zero_le_one (Real.sqrt_nonneg _)
  have hc : (F*H)ᴴ*(F*H)=K*K := by
    rw [conjTranspose_mul,hh,Matrix.mul_assoc,← Matrix.mul_assoc Fᴴ,he]
    unfold K H
    rw [diag_mul,diag_mul,diag_mul]
    apply congrArg (diagOp U)
    funext i
    rw [← hs i]
    unfold k p
    rcases le_total 1 (s i) with h|h
    · rw [min_eq_left h,max_eq_right h]
      have hn : s i ≠ 0 := (zero_lt_one.trans_le h).ne'
      field_simp
      rw [sq]
    · rw [min_eq_right h,max_eq_left h]
      simp [sq]
  refine ⟨F*H,K,⟨?_,D,hd,?_,?_⟩,hk.isHermitian.eq,hc.symm,?_⟩
  · rw [hc]
    unfold K
    rw [diag_mul,← diag_one U,diag_sub]
    apply diag_pos
    intro i
    rw [sub_nonneg,← sq]
    exact pow_le_one₀ (le_min zero_le_one (Real.sqrt_nonneg _)) (min_le_left _ _)
  · rw [hc]
    unfold K D
    rw [diag_mul,diag_mul]
    apply congrArg (diagOp U)
    funext i
    unfold k p
    rcases le_total 1 (s i) with h|h
    · rw [min_eq_left h,one_mul,one_mul]
    · rw [max_eq_left h,sub_self,mul_zero]
  · have hx : H*(1+D)=1 := by
      unfold H D
      rw [← diag_one U,diag_add,diag_mul]
      apply congrArg (diagOp U)
      funext i
      rw [add_sub_cancel,inv_mul_cancel₀ (hp i).ne']
    calc F = F*(H*(1+D)) := by rw [hx,Matrix.mul_one]
         _ = _ := by rw [← Matrix.mul_assoc,Matrix.mul_add,Matrix.mul_one]
  · unfold K
    rw [← diag_one U,diag_sub,diag_mul,diag_trace]
    apply sum_congr rfl
    intro i _
    change (1-k i)*(1-k i)=max 0 (1-s i)^2
    unfold k
    rcases le_total 1 (s i) with h|h
    · rw [min_eq_left h,max_eq_left (sub_nonpos.mpr h)];ring
    · rw [min_eq_right h,max_eq_right (sub_nonneg.mpr h)];ring

end LinearTest.Internal.Improvement

import Advance.RankDiagonal

/-! Every finite lazy power is an exact finite average of conjugations. -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup
variable {n J : Type} [Fintype n] [DecidableEq n] [Fintype J] [Nonempty J]
  {S F B R P Q : Matrix n n ℂ} {κ α η : ℝ}

open Adjoint Center
attribute [local instance] Matrix.frobeniusNormedSpace
variable {I : Type} [Fintype I]

omit [DecidableEq n] [Nonempty J] in
theorem rank_mean_prod (A : J × I → Matrix n n ℂ) :
    mean A = mean (fun j => mean (fun i => A (j,i))) := by
  simp only [mean,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,
    ← Finset.smul_sum,smul_smul,mul_inv]

omit [DecidableEq n] in
theorem rank_mean_bool (A : Bool → Matrix n n ℂ) :
    mean A = halfSum (A true) (A false) := by
  rw [mean,Fintype.card_bool,Fintype.sum_bool,Nat.cast_ofNat,halfSum,one_div]

theorem rank_kraus (v : J → unitaryGroup n ℂ) (b : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (w : I → unitaryGroup n ℂ),
      ∀ A, (lazyMatrix v ^ b) A = mean (fun i => act (w i) A) := by
  induction b with
  | zero =>
    refine ⟨Unit,inferInstance,inferInstance,fun _ => 1,fun A => ?_⟩
    simp [mean,act_one]
  | succ b ih =>
    obtain ⟨K,hK,hk,w,hw⟩ := ih
    let c (j : J) (x y : Bool) : unitaryGroup n ℂ :=
      if y then 1 else if x then v j else (v j)⁻¹
    let t (i : J × (Bool × (Bool × K))) := c i.1 i.2.1 i.2.2.1 * w i.2.2.2
    refine ⟨_,inferInstance,inferInstance,t,fun A => ?_⟩
    have hu (u : unitaryGroup n ℂ) :
        mean (fun l => act (u * w l) A) = act u ((lazyMatrix v ^ b) A) := by
      rw [hw]
      simp only [act_mul]
      simp only [mean,act,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,
        Matrix.sum_mul]
    rw [pow_succ',Module.End.mul_apply,lazyMatrix_mean,rank_mean_prod]
    apply congrArg mean
    funext j
    rw [rank_mean_prod,rank_mean_bool]
    simp only [rank_mean_prod,rank_mean_bool,t,hu,c,if_true,Bool.false_eq_true,
      if_false,act_one,matrixPair]

end LinearTest.Internal.Improvement

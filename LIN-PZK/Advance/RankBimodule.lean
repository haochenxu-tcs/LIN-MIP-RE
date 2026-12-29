import Advance.RankExpand

/-! Bimodularity over the algebra commuting with the tuple. -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup
variable {n J : Type} [Fintype n] [DecidableEq n] [Fintype J] [Nonempty J]
  {S F B R P Q : Matrix n n ℂ} {κ α η : ℝ}

open Adjoint
attribute [local instance] Matrix.frobeniusNormedSpace

private theorem rank_act_bimod (u : unitaryGroup n ℂ)
    (hp : Commute u.val P) (hq : Commute u.val Q) (A : Matrix n n ℂ) :
    act u (P*A*Q) = P * act u A * Q := by
  have hqi : Q*(u⁻¹).val = (u⁻¹).val*Q := by
    calc
      _ = (u⁻¹).val * u.val * Q * (u⁻¹).val := by
        rw [show (u⁻¹).val * u.val = 1 from u.property.1,Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_assoc (u⁻¹).val u.val,hq.eq,Matrix.mul_assoc,
        Matrix.mul_assoc,show u.val * (u⁻¹).val = 1 from u.property.2,Matrix.mul_one]
  rw [act,act,← Matrix.mul_assoc u.val,← Matrix.mul_assoc u.val,hp.eq]
  simp only [Matrix.mul_assoc,hqi]

private theorem rank_comm_inv (u : unitaryGroup n ℂ) (hp : Commute u.val P) :
    Commute (u⁻¹).val P := by
  change (u⁻¹).val * P = P * (u⁻¹).val
  calc
    _ = (u⁻¹).val * u.val * P * (u⁻¹).val := by
      rw [Matrix.mul_assoc (u⁻¹).val u.val,hp.eq,Matrix.mul_assoc,Matrix.mul_assoc,
        show u.val * (u⁻¹).val = 1 from u.property.2,Matrix.mul_one]
    _ = _ := by rw [show (u⁻¹).val * u.val = 1 from u.property.1,Matrix.one_mul]

theorem rank_walk_bimod (v : J → unitaryGroup n ℂ) (b : ℕ)
    (hp : ∀ j, Commute (v j).val P) (hq : ∀ j, Commute (v j).val Q)
    (A : Matrix n n ℂ) :
    (lazyMatrix v ^ b) (P*A*Q) = P * (lazyMatrix v ^ b) A * Q := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ',Module.End.mul_apply,ih,Module.End.mul_apply,lazyMatrix_mean,lazyMatrix_mean]
    have hu (j : J) (X : Matrix n n ℂ) :
        matrixPair (v j) (P*X*Q)=P*matrixPair (v j) X*Q := by
      rw [matrixPair,matrixPair,rank_act_bimod _ (hp j) (hq j),
        rank_act_bimod _ (rank_comm_inv _ (hp j)) (rank_comm_inv _ (hq j))]
      simp only [halfSum,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul]
    simp only [mean,hu,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul]

theorem rank_walk_fixed (v : J → unitaryGroup n ℂ) (b : ℕ)
    (hp : ∀ j, Commute (v j).val P) : (lazyMatrix v ^ b) P = P := by
  have h := rank_walk_bimod v b hp (fun _ => Commute.one_right _) 1
  rwa [Matrix.mul_one,Matrix.mul_one,(power_channel v b).unital,Matrix.mul_one,Matrix.mul_one] at h

end LinearTest.Internal.Improvement

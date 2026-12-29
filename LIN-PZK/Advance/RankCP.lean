import Advance.RankKraus

/-! Positivity of every finite matrix amplification of a lazy power. -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup
variable {n J : Type} [Fintype n] [DecidableEq n] [Fintype J] [Nonempty J]
  {S F B R P Q : Matrix n n ℂ} {κ α η : ℝ}

open Adjoint
attribute [local instance] Matrix.frobeniusNormedSpace
variable {I : Type} [Fintype I]

def rankArray (A : I → I → Matrix n n ℂ) : Matrix (I × n) (I × n) ℂ :=
  Matrix.of fun i j => A i.1 j.1 i.2 j.2

theorem rank_array_act (u : unitaryGroup n ℂ) {A : I → I → Matrix n n ℂ}
    (h : (rankArray A).PosSemidef) :
    (rankArray fun i j => act u (A i j)).PosSemidef := by
  classical
  let V : Matrix (I × n) (I × n) ℂ :=
    Matrix.of fun i j => if i.1 = j.1 then u.val i.2 j.2 else 0
  have hv : V * rankArray A * Vᴴ = rankArray (fun i j => act u (A i j)) := by
    ext ⟨i,k⟩ ⟨j,l⟩
    change _ = (u.val * A i j * u.valᴴ) k l
    simp only [Matrix.mul_apply,rankArray,Matrix.of_apply,conjTranspose_apply,V,
      Fintype.sum_prod_type,apply_ite star,star_zero,ite_mul,mul_ite,zero_mul,mul_zero,
      ← Finset.ite_sum_zero,Finset.sum_ite_eq,mem_univ,if_true]
  rw [← hv]
  exact h.mul_mul_conjTranspose_same V

theorem rank_complete_positive (v : J → unitaryGroup n ℂ) (b : ℕ)
    {A : I → I → Matrix n n ℂ} (h : (rankArray A).PosSemidef) :
    (rankArray fun i j => (lazyMatrix v ^ b) (A i j)).PosSemidef := by
  obtain ⟨K,hK,hn,w,hw⟩ := rank_kraus v b
  have hp : (∑ k, rankArray (fun i j => act (w k) (A i j))).PosSemidef := by
    classical
    induction (univ : Finset K) using Finset.induction_on with
    | empty => rw [sum_empty]; exact PosSemidef.zero
    | @insert k S hk ih => rw [sum_insert hk];exact (rank_array_act (w k) h).add ih
  convert scale_pos (show 0 ≤ (Fintype.card K : ℝ)⁻¹ by positivity) hp using 1
  ext ⟨i,k⟩ ⟨j,l⟩
  simp only [rankArray,Matrix.of_apply,hw,mean,Matrix.smul_apply,Matrix.sum_apply]

end LinearTest.Internal.Improvement

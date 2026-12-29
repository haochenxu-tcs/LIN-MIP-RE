import Advance.LineHamming
import Advance.UnitSign

/-! Correcting an inverse conjugate on a repaired ambient space.
The offset zero uses the actual identity irrespective of the value of
the represented table at the group identity. -/
noncomputable section
namespace LinearTest.Path
open Matrix Filter Equiv
open LinearTest.Internal
open scoped Matrix Classical Topology
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {X Z : Type} [Fintype Z] [DecidableEq Z]

omit [DecidableEq Z] in
theorem inverse_distance (V : Perm Z) (M : Matrix Z Z ℂ) :
    delta (pointColumns (V⁻¹ : Perm Z)) Mᴴ = delta (pointColumns V) M := by
  rw [← pointColumns_adjoint,delta,delta,← conjTranspose_sub,
    Matrix.frobenius_norm_conjTranspose]

theorem conjugate_packet (C : Subalgebra ℂ (Matrix Z Z ℂ)) (hc : ∀ M ∈ C, Mᴴ ∈ C)
    (e : Perm X →* Perm Z) (U V B Y : Perm X)
    (hY : Y = (U * B * U⁻¹)⁻¹) (hU : U = 1 ∨ U = V)
    (A : Perm Z) (ha : pointColumns A ∈ C)
    (M : Matrix Z Z ℂ) (hm : M ∈ C) :
    ∃ D ∈ C, delta (pointColumns (e Y)) D ^ 2 ≤
      4 * Hamming.d (e B) A +
        2 * delta (pointUnitary (e V) * pointUnitary A * (pointUnitary (e V))⁻¹).val M ^ 2 := by
  let T := pointUnitary (e V) * pointUnitary A * (pointUnitary (e V))⁻¹
  let W := e U * A * (e U)⁻¹
  let R := e U * e B * (e U)⁻¹
  have hV : e Y = R⁻¹ := by rw [hY,map_inv,map_mul,map_mul,map_inv]
  have hv : ∃ N ∈ C, delta (pointColumns W) N ≤ delta T.val M := by
    rcases hU with hU|hU
    · have hw : W = A := by unfold W;rw [hU,map_one,one_mul,inv_one,mul_one]
      refine ⟨_,ha,?_⟩
      rw [hw,delta,sub_self,norm_zero,zero_div]
      exact div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
    · have ht : pointUnitary W = T := by
        unfold W T
        rw [hU,pointUnitary_mul,pointUnitary_mul,pointUnitary_inv]
      exact ⟨M,hm,by rw [← ht];exact le_rfl⟩
  obtain ⟨N,hn,he⟩ := hv
  refine ⟨Nᴴ,hc _ hn,?_⟩
  rw [hV,inverse_distance]
  have hw : delta (pointColumns R) (pointColumns W)^2 = 2 * Hamming.d (e B) A := by
    change HS.dist₂ (pointUnitary R) (pointUnitary W)^2 = _
    rw [pointUnitary_squared]
    unfold R W
    rw [Hamming.invariant.right,Hamming.invariant.left]
  have htri : delta (pointColumns R) N ≤ delta (pointColumns R) (pointColumns W) +
      delta (pointColumns W) N := by
    rw [delta,delta,delta,← add_div]
    exact div_le_div_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub _ _ _) (Real.sqrt_nonneg _)
  have ha' := htri.trans (add_le_add le_rfl he)
  have hp : 0 ≤ delta (pointColumns R) N := div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have hs := pow_le_pow_left₀ hp ha' 2
  change delta (pointColumns R) N ^2 ≤ 4 * Hamming.d (e B) A + 2 * delta T.val M ^2
  linarith only [hs,hw,sq_nonneg (delta (pointColumns R) (pointColumns W) - delta T.val M)]

end LinearTest.Path

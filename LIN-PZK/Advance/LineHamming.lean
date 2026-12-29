import Advance.LineFrame

/-! # Converting actual permutation defects into the exact G.1 input laws -/
noncomputable section
namespace LinearTest.Path
open Matrix Finset Equiv Filter Atom Correction
open scoped Matrix Classical Topology
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 4096

open ExpanderMass
open scoped BigOperators

variable {Z F : Type} [Fintype Z] [DecidableEq Z] [Group F] [Fintype F]

theorem pointUnitary_mul (Y W : Perm Z) :
    pointUnitary (Y*W) = pointUnitary Y * pointUnitary W := by
  apply Subtype.ext
  exact (pointColumns_mul W Y).symm

omit [DecidableEq Z] in
theorem pointColumns_squared (Y W : Perm Z) :
    ‖pointColumns Y - pointColumns W‖^2 / Fintype.card Z = 2 * Hamming.d Y W := by
  have hn (V : Perm Z) : ‖pointColumns V‖^2 = Fintype.card Z := by
    rw [HS.sq_trace,pointColumns_trace,agreements_self,Complex.ofReal_re]
  have he : points {x | Y x ≠ W x} = univ.filter (fun x => Y x ≠ W x) := by ext; simp
  rw [matrix_sub_sq,hn,hn,pointColumns_trace,Complex.ofReal_re,Hamming.d,density,he,
    ← mul_div_assoc]
  apply congrArg (fun x : ℝ => x / Fintype.card Z)
  linarith only [agreements_disagreement Y W]

theorem pointUnitary_squared (Y W : Perm Z) :
    HS.dist₂ (pointUnitary Y) (pointUnitary W)^2 = 2 * Hamming.d Y W := by
  rw [HS.dist₂,div_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  exact pointColumns_squared Y W

theorem point_defect (V : F → Perm Z) (a b : F) :
    ‖(pointUnitary (V (a*b))).val -
      (pointUnitary (V a)).val * (pointUnitary (V b)).val‖^2 / Fintype.card Z =
        2 * Hamming.d (V (a*b)) (V a * V b) := by
  rw [← pointUnitary_squared, pointUnitary_mul, HS.dist₂,div_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  rfl

def permutationDefect (V : F → Perm Z) (a : F) :=
  𝔼 b, Hamming.d (V (a*b)) (V a * V b)

theorem point_etaAt (V : F → Perm Z) (a : F) :
    etaAt (fun g => pointUnitary (V g)) a = 2 * permutationDefect V a := by
  rw [etaAt,permutationDefect,expect_div,mul_expect]
  exact expect_congr rfl fun b _ => point_defect V a b

theorem point_eta (V : F → Perm Z) :
    eta (fun g => pointUnitary (V g)) = 2 * (𝔼 a, permutationDefect V a) := by
  rw [eta,expect_div,mul_expect]
  exact expect_congr rfl fun a _ => point_etaAt V a

theorem point_etaLaw (V : F → Perm Z) (ν : F → ℝ) :
    etaLaw (fun g => pointUnitary (V g)) ν = 2 * ∑ a, ν a * permutationDefect V a := by
  rw [etaLaw,sum_div,Finset.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_div_assoc]
  change ν a * etaAt (fun g => pointUnitary (V g)) a = _
  rw [point_etaAt]
  ring

end LinearTest.Path

import LinearTest.AtomFamily
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Data.Matrix.Rank

/-!
# Unitary changes of coordinates

An equivalence of the index types followed by conjugation preserves the
normalized distance, the codimension of the fixed space and the value of
any signed word under transport.
-/

noncomputable section
namespace LinearTest.Frame
open Matrix
open scoped Matrix
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {X Y I : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

private def rename (e : X ≃ Y) (U : unitaryGroup X ℂ) : unitaryGroup Y ℂ := by
  refine ⟨reindexAlgEquiv ℂ ℂ e U.val, ?_⟩
  apply mem_unitaryGroup_iff'.mpr
  change reindexAlgEquiv ℂ ℂ e U.valᴴ * reindexAlgEquiv ℂ ℂ e U.val = 1
  rw [← map_mul, show U.valᴴ * U.val = 1 from U.property.1, map_one]

private def relabel (e : X ≃ Y) : ↥(unitaryGroup X ℂ) ≃* ↥(unitaryGroup Y ℂ) where
  toFun := rename e
  invFun := rename e.symm
  left_inv U := Subtype.ext ((reindexAlgEquiv ℂ ℂ e).symm_apply_apply U.val)
  right_inv U := Subtype.ext ((reindexAlgEquiv ℂ ℂ e).apply_symm_apply U.val)
  map_mul' U W := Subtype.ext (map_mul (reindexAlgEquiv ℂ ℂ e) U.val W.val)

/-- The target basis change acts by conjugation after relabelling. -/
def map (e : X ≃ Y) (V : unitaryGroup Y ℂ) :
    ↥(unitaryGroup X ℂ) ≃* ↥(unitaryGroup Y ℂ) :=
  (relabel e).trans (MulAut.conj V)

theorem map_val (e : X ≃ Y) (V : unitaryGroup Y ℂ) (U : unitaryGroup X ℂ) :
    (map e V U).val = V.val * reindex e e U.val * V.valᴴ := rfl

private theorem map_sub_val (e : X ≃ Y) (V : unitaryGroup Y ℂ) (U W : unitaryGroup X ℂ) :
    (map e V U).val - (map e V W).val = V.val * reindex e e (U.val - W.val) * (V⁻¹).val := by
  rw [map_val, map_val, ← Matrix.sub_mul, ← Matrix.mul_sub]
  rfl

omit [DecidableEq X] [DecidableEq Y] in
private theorem reindex_norm (e : X ≃ Y) (M : Matrix X X ℂ) :
    ‖reindex e e M‖ = ‖M‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), HS.sq_entries, HS.sq_entries]
  exact Fintype.sum_equiv e.symm _ _ (fun i =>
    Fintype.sum_equiv e.symm _ _ (fun _ => rfl))

theorem dist_map (e : X ≃ Y) (V : unitaryGroup Y ℂ) (U W : unitaryGroup X ℂ) :
    HS.dist₂ (map e V U) (map e V W) = HS.dist₂ U W := by
  rw [HS.dist₂, HS.dist₂, map_sub_val, HS.right, HS.left, reindex_norm,
    Fintype.card_congr e]

theorem rank_map (e : X ≃ Y) (V : unitaryGroup Y ℂ) (U : unitaryGroup X ℂ) :
    ((map e V U).val - 1).rank = (U.val - 1).rank := by
  have he := map_sub_val e V U 1
  rw [map_one] at he
  change (map e V U).val - 1 = V.val * reindex e e (U.val - 1) * (V⁻¹).val at he
  rw [he, Matrix.rank_mul_eq_left_of_isUnit_det _ _ (UnitaryGroup.det_isUnit (V⁻¹)),
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ (UnitaryGroup.det_isUnit V),
    Matrix.rank_reindex]

theorem rank_symm (e : X ≃ Y) (V W : unitaryGroup Y ℂ) :
    (((map e V).symm W).val - 1).rank = (W.val - 1).rank := by
  simpa only [MulEquiv.apply_symm_apply] using (rank_map e V ((map e V).symm W)).symm

theorem move (e : X ≃ Y) (V : unitaryGroup Y ℂ) (g : I → unitaryGroup X ℂ)
    (w : List (I × Bool)) :
    Words.word (Atom.orient (fun i => map e V (g i))) w =
      map e V (Words.word (Atom.orient g) w) := by
  induction w with
  | nil => rw [Words.word, Words.word, map_one]
  | cons z w ih =>
    rw [Words.word, Words.word, map_mul, ih]
    unfold Atom.orient
    split
    · rfl
    · rw [map_inv]

end LinearTest.Frame

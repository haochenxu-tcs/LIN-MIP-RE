import LinearTest.Marker
import LinearTest.HilbertSchmidt
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Complex unitary coordinates for the signed marker model (P 2.2)

The same coordinates work on the entire centralizer. Its signed action is
faithful and the involution pairing the regular basis acts by minus identity.
-/

noncomputable section
namespace LinearTest.Marker.Pairing
open Matrix Finset
open scoped Matrix
variable {Ω : Type} (P : Pairing Ω)

section Coordinates
variable [Fintype P.Index] [DecidableEq P.Index]

def signedMatrix (s : P.Central) : Matrix P.Index P.Index ℂ :=
  LinearMap.toMatrixAlgEquiv' (P.signed ℂ s).toLinearMap

theorem signedMatrix_unitary (s : P.Central) : P.signedMatrix s ∈ unitaryGroup P.Index ℂ := by
  obtain ⟨e,h⟩ := P.signed_perm ℂ s
  apply mem_unitaryGroup_iff.mpr
  ext i j
  obtain ⟨a,ha,hi⟩ := h i
  obtain ⟨b,_,hj⟩ := h j
  have entry (i : P.Index) (c : ℂ)
      (hc : ∀ f, P.signed ℂ s f i = c * f (e i)) (k : P.Index) :
      P.signedMatrix s i k = c * (if e i = k then 1 else 0) := by
    change LinearMap.toMatrix' (P.signed ℂ s).toLinearMap i k = _
    rw [LinearMap.toMatrix'_apply]
    exact hc _
  rw [star_eq_conjTranspose, Matrix.mul_apply, Finset.sum_eq_single (e i)]
  · rw [conjTranspose_apply, entry i a hi, entry j b hj, Matrix.one_apply]
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl, if_pos rfl]
      have he : a = b := by simpa using (hi (fun _ => 1)).symm.trans (hj (fun _ => 1))
      subst b
      rcases ha with rfl|rfl <;> simp
    · simp [hij, Ne.symm hij]
  · intro k _ hk
    rw [entry i a hi, if_neg (Ne.symm hk), mul_zero, zero_mul]
  · intro h'
    exact (h' (mem_univ _)).elim

variable {d : ℕ} (e : P.Index ≃ Fin d)

def coordinates : P.Central →* unitaryGroup (Fin d) ℂ where
  toFun s := ⟨reindexAlgEquiv ℂ ℂ e (P.signedMatrix s), by
    apply mem_unitaryGroup_iff.mpr
    have hs := mem_unitaryGroup_iff.mp (P.signedMatrix_unitary s)
    change reindexAlgEquiv ℂ ℂ e (P.signedMatrix s) *
      reindexAlgEquiv ℂ ℂ e (star (P.signedMatrix s)) = _
    rw [← map_mul,hs,map_one]⟩
  map_one' := by
    apply Subtype.ext
    have h : (P.signed ℂ 1).toLinearMap = 1 := by rw [map_one]; rfl
    change reindexAlgEquiv ℂ ℂ e (P.signedMatrix 1) = 1
    rw [signedMatrix,h,map_one,map_one]
  map_mul' s t := by
    apply Subtype.ext
    have h : (P.signed ℂ (s*t)).toLinearMap =
        (P.signed ℂ s).toLinearMap * (P.signed ℂ t).toLinearMap := by rw [map_mul]; rfl
    change reindexAlgEquiv ℂ ℂ e (P.signedMatrix (s*t)) =
      reindexAlgEquiv ℂ ℂ e (P.signedMatrix s) * reindexAlgEquiv ℂ ℂ e (P.signedMatrix t)
    unfold signedMatrix
    rw [h,map_mul,map_mul]

theorem coordinates_marker : P.coordinates e P.marker = -1 := by
  apply Subtype.ext
  have h : (P.signed ℂ P.marker).toLinearMap = -1 := LinearMap.ext (P.negative (K := ℂ))
  change reindexAlgEquiv ℂ ℂ e (P.signedMatrix P.marker) = -1
  rw [signedMatrix,h,map_neg,map_one,map_neg,map_one]

theorem coordinates_injective : Function.Injective (P.coordinates e) := by
  intro s t h
  have he := congrArg Subtype.val h
  have hm := (reindexAlgEquiv ℂ ℂ e).injective he
  have hl := LinearMap.toMatrixAlgEquiv'.injective hm
  apply P.signed_injective (K := ℂ) (by norm_num)
  apply LinearEquiv.ext
  exact fun f => LinearMap.congr_fun hl f

end Coordinates

theorem faithful_model [Finite P.Index] [Nonempty P.Index] :
    ∃ (d : ℕ) (_ : 0 < d) (π : P.Central →* unitaryGroup (Fin d) ℂ),
      Function.Injective π ∧ π P.marker = -1 := by
  classical
  letI := Fintype.ofFinite P.Index
  let e := Fintype.equivFin P.Index
  exact ⟨_, Fintype.card_pos, P.coordinates e, P.coordinates_injective e, P.coordinates_marker e⟩

theorem unitary_model [Finite P.Index] [Nonempty P.Index] :
    ∃ (d : ℕ) (_ : 0 < d) (π : P.Central →* unitaryGroup (Fin d) ℂ), π P.marker = -1 := by
  obtain ⟨d,hd,π,_,h⟩ := P.faithful_model
  exact ⟨d,hd,π,h⟩

end LinearTest.Marker.Pairing

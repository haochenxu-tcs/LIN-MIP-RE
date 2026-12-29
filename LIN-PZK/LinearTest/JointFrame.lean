import LinearTest.Frame
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.LinearAlgebra.Matrix.Spectrum

/-!
# Coordinates for a commuting Hermitian family in the finite center argument

We retain only the nonzero joint eigenspaces. Each distinct character
labels one atom and its multiplicity is the dimension of that eigenspace.
The indexing family of matrices may be infinite.
-/
noncomputable section
namespace LinearTest.Frame
open Matrix Module.End Atom
open scoped Matrix Function

variable {X I : Type} [Fintype X] [DecidableEq X]

section Spectral
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

private theorem grouped {A : Type} [Fintype A] [DecidableEq A]
    (H : A → Submodule ℂ V)
    (hh : OrthogonalFamily ℂ (fun a => H a) (fun a => (H a).subtypeₗᵢ))
    (ht : iSup H = ⊤) :
    ∃ B : OrthonormalBasis (Pt (fun a => Module.finrank ℂ (H a))) ℂ V,
      ∀ x, B x ∈ H x.1 := by
  have hi : DirectSum.IsInternal H :=
    hh.isInternal_iff.mpr (by rw [ht,Submodule.top_orthogonal_eq_bot])
  let b := fun a => stdOrthonormalBasis ℂ (H a)
  exact ⟨hi.collectedOrthonormalBasis hh b, hi.collectedOrthonormalBasis_mem hh b⟩

private theorem spectral (T : I → Module.End ℂ V)
    (hs : ∀ i, (T i).IsSymmetric) (hp : Pairwise (Commute on T)) :
    ∃ (A : Type) (_ : Fintype A) (r : A → ℕ)
      (B : OrthonormalBasis (Pt r) ℂ V) (f : I → A → ℂ),
      (∀ a, 0 < r a) ∧ Function.Injective (fun a i => f i a) ∧
      ∀ i x, T i (B x) = f i x.1 • B x := by
  classical
  let E := fun χ : I → ℂ => ⨅ i, eigenspace (T i) (χ i)
  have ho : OrthogonalFamily ℂ (fun χ => E χ) (fun χ => (E χ).subtypeₗᵢ) :=
    LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces hs
  let A := {χ : I → ℂ // E χ ≠ ⊥}
  letI : Fintype A := ho.independent.fintypeNeBotOfFiniteDimensional
  let H := fun a : A => E a.val
  have hh : OrthogonalFamily ℂ (fun a => H a) (fun a => (H a).subtypeₗᵢ) :=
    ho.comp (f := fun a : A => a.val) Subtype.val_injective
  have ht : iSup H = ⊤ := (iSup_ne_bot_subtype E).trans
    (LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute hs hp)
  obtain ⟨B,hB⟩ := grouped H hh ht
  refine ⟨A,inferInstance,fun a => Module.finrank ℂ (H a),B,fun i a => a.val i,?_,?_,?_⟩
  · intro a
    exact Nat.pos_of_ne_zero (fun h => a.property (Submodule.finrank_eq_zero.mp h))
  · intro a c h
    exact Subtype.ext h
  · intro i x
    have hm : B x ∈ E x.1.val := hB x
    exact mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hm i)

end Spectral

private theorem joint_basis (M : I → Matrix X X ℂ)
    (hM : ∀ i, (M i).IsHermitian) (hc : ∀ i j, Commute (M i) (M j)) :
    ∃ (A : Type) (_ : Fintype A) (r : A → ℕ) (e : X ≃ Pt r)
      (B : OrthonormalBasis X ℂ (EuclideanSpace ℂ X)) (f : I → A → ℂ),
      (∀ a, 0 < r a) ∧ Function.Injective (fun a i => f i a) ∧
      ∀ i x, toEuclideanLin (M i) (B x) = f i (e x).1 • B x := by
  classical
  let T := fun i => toEuclideanLin (M i)
  have hs : ∀ i, (T i).IsSymmetric := fun i => isHermitian_iff_isSymmetric.mp (hM i)
  have hp : Pairwise (Commute on T) := by
    intro i j _
    exact (hc i j).map (Matrix.toLinAlgEquiv (PiLp.basisFun 2 ℂ X))
  obtain ⟨A,ft,r,B,f,hr,hsf,hf⟩ := spectral T hs hp
  let e : X ≃ Pt r := Fintype.equivOfCardEq
    (finrank_euclideanSpace.symm.trans (Module.finrank_eq_card_basis B.toBasis))
  refine ⟨A,ft,r,e,B.reindex e.symm,f,hr,hsf,?_⟩
  intro i x
  rw [OrthonormalBasis.reindex_apply]
  exact hf i (e x)

private theorem diagonal_unitary (M : I → Matrix X X ℂ)
    (B : OrthonormalBasis X ℂ (EuclideanSpace ℂ X)) (l : I → X → ℂ)
    (he : ∀ i x, toEuclideanLin (M i) (B x) = l i x • B x) :
    ∃ W : unitaryGroup X ℂ, ∀ i, W.valᴴ * M i * W.val = diagonal (l i) := by
  let W : unitaryGroup X ℂ :=
    ⟨(EuclideanSpace.basisFun X ℂ).toBasis.toMatrix B.toBasis,
     (EuclideanSpace.basisFun X ℂ).toMatrix_orthonormalBasis_mem_unitary B⟩
  refine ⟨W, ?_⟩
  intro i
  have hm : M i * W.val = W.val * diagonal (l i) := by
    ext x y
    rw [mul_diagonal,mul_comm]
    exact congrArg (fun v : EuclideanSpace ℂ X => v x) (he i y)
  rw [Matrix.mul_assoc,hm,← Matrix.mul_assoc,show W.valᴴ * W.val = 1 from W.property.1,
    Matrix.one_mul]

private theorem permute_diagonal {Y : Type} [Fintype Y] [DecidableEq Y]
    (e : X ≃ Y) (W : unitaryGroup X ℂ) (M : Matrix X X ℂ) (d : Y → ℂ)
    (h : W.valᴴ * M * W.val = diagonal (fun x => d (e x))) :
    let V := map e 1 W⁻¹
    V.val * reindex e e M * V.valᴴ = diagonal d := by
  dsimp only
  rw [map_val]
  change (1 * reindex e e W.valᴴ * (1 : Matrix Y Y ℂ)ᴴ) * reindex e e M *
    (1 * reindex e e W.valᴴ * (1 : Matrix Y Y ℂ)ᴴ)ᴴ = _
  simp only [conjTranspose_one,Matrix.one_mul,Matrix.mul_one,conjTranspose_reindex,
    conjTranspose_conjTranspose]
  change reindexAlgEquiv ℂ ℂ e W.valᴴ * reindexAlgEquiv ℂ ℂ e M *
    reindexAlgEquiv ℂ ℂ e W.val = _
  rw [← map_mul,← map_mul,h,reindexAlgEquiv_apply]
  ext i j
  simp [reindex_apply, diagonal_apply]

theorem simultaneous (M : I → Matrix X X ℂ)
    (hM : ∀ i, (M i).IsHermitian) (hc : ∀ i j, Commute (M i) (M j)) :
    ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (r : A → ℕ) (e : X ≃ Pt r)
      (V : U r) (f : I → A → ℂ),
      (∀ a, 0 < r a) ∧ Function.Injective (fun a i => f i a) ∧
      ∀ i, V.val * reindex e e (M i) * V.valᴴ = diagA r (f i) := by
  classical
  obtain ⟨A,ft,r,e,B,f,hr,hsep,he⟩ := joint_basis M hM hc
  obtain ⟨W,hw⟩ := diagonal_unitary M B (fun i x => f i (e x).1) he
  exact ⟨A,ft,inferInstance,r,e,map e 1 W⁻¹,f,hr,hsep,
    fun i => permute_diagonal e W (M i) (fun a => f i a.1) (hw i)⟩

theorem simultaneous_signs (M : I → unitaryGroup X ℂ)
    (hM : ∀ i, (M i).val.IsHermitian) (hc : ∀ i j, Commute (M i) (M j)) :
    ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (r : A → ℕ) (e : X ≃ Pt r)
      (V : U r) (s : I → A → Bool),
      (∀ a, 0 < r a) ∧ Function.Injective (fun a i => s i a) ∧
      ∀ i, (map e V (M i)).val = diagA r (signs (s i)) := by
  classical
  obtain ⟨A,ft,de,r,e,V,f,hr,hsep,he⟩ := simultaneous (fun i => (M i).val) hM
    (fun i j => congrArg Subtype.val (hc i j).eq)
  have hm (i : I) : (map e V (M i)).val = diagA r (f i) := he i
  have hs (i : I) (a : A) : f i a = 1 ∨ f i a = -1 := by
    have hq : M i * M i = 1 := by
      apply Subtype.ext
      change (M i).val * (M i).val = 1
      have hv : (M i).val * (M i).valᴴ = 1 := (M i).property.2
      rw [(hM i).eq] at hv
      exact hv
    have ht : (map e V (M i)).val * (map e V (M i)).val = 1 := by
      change (map e V (M i) * map e V (M i)).val = _
      rw [← map_mul,hq,map_one]
      rfl
    rw [hm,diagA,diagonal_mul_diagonal] at ht
    let x : Pt r := ⟨a,0,hr a⟩
    have hv := congrArg (fun m : Matrix (Pt r) (Pt r) ℂ => m x x) ht
    simp only [diagonal_apply_eq,Matrix.one_apply_eq] at hv
    apply eq_or_eq_neg_of_sq_eq_sq
    rw [sq,one_pow]
    exact hv
  let s := fun i a => if f i a = 1 then true else false
  have hz (i : I) : f i = signs (s i) := by
    funext a
    by_cases h : f i a = 1
    · simp [signs,s,h]
    · simpa [signs,s,h] using (hs i a).resolve_left h
  refine ⟨A,ft,de,r,e,V,s,hr,?_,fun i => by rw [hm,hz]⟩
  intro a b hab
  apply hsep
  funext i
  change f i a = f i b
  rw [hz]
  simp [signs,show s i a = s i b from congrFun hab i]

end LinearTest.Frame

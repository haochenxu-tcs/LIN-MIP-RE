import LinearTest.Frame
import LinearTest.AtomExtension
import LinearTest.WeightedCorrection
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Extending atom coordinates through an isometry (P G.1 to G.2)

The enlarged center has one new atom of the complementary rank. We choose
a single new basis that realizes every padded operator as its original
coordinate matrix on the old atoms, with the identity on the new atom.
-/

noncomputable section
namespace LinearTest.Frame
open Matrix
open scoped Matrix InnerProductSpace

section Completion
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

private def columns (M : Matrix Y X ℂ) (j : X) : EuclideanSpace ℂ Y :=
  (EuclideanSpace.equiv _ _).symm fun i => M i j

omit [Fintype X] [DecidableEq X] [DecidableEq Y] in
private theorem columns_inner (M : Matrix Y X ℂ) (i j : X) :
    ⟪columns M i, columns M j⟫_ℂ = (Mᴴ * M) i j := by
  rw [PiLp.inner_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [conjTranspose_apply, RCLike.inner_apply, mul_comm]
  rfl

omit [Fintype X] in
theorem unitary_of_columns (M : Matrix Y X ℂ) (hM : Mᴴ * M = 1)
    (f : X → Y) (hf : Function.Injective f) :
    ∃ U : unitaryGroup Y ℂ, ∀ i j, U.val i (f j) = M i j := by
  let v := Function.extend f (columns M) (fun _ => 0)
  have hv (j : X) : v (f j) = columns M j := hf.extend_apply _ _ _
  have h : Orthonormal ℂ ((Set.range f).restrict v) := by
    apply orthonormal_iff_ite.mpr
    rintro ⟨_,i,rfl⟩ ⟨_,j,rfl⟩
    simp only [Set.restrict_apply, hv, columns_inner, hM, Matrix.one_apply,
      Subtype.ext_iff, hf.eq_iff]
  obtain ⟨b,hb⟩ := h.exists_orthonormalBasis_extension_of_card_eq finrank_euclideanSpace
  let P : Matrix Y Y ℂ := Matrix.of fun i j => b j i
  have he (j : Y) : columns P j = b j := by
    apply PiLp.ext
    intro i
    rfl
  have hp : Pᴴ * P = 1 := by
    ext i j
    rw [← columns_inner, he, he, Matrix.one_apply]
    exact orthonormal_iff_ite.mp b.orthonormal i j
  refine ⟨⟨P,hp,Matrix.mul_eq_one_comm.mp hp⟩,fun i j => ?_⟩
  change b (f j) i = M i j
  rw [hb _ (Set.mem_range_self j), hv]
  rfl

end Completion

section Transport
variable {n d X Y : Type} [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

private theorem retag_mul {m m' p p' q q' : Type} [Fintype p] [Fintype p']
    (a : m ≃ m') (b : p ≃ p') (c : q ≃ q') (A : Matrix m p ℂ) (B : Matrix p q ℂ) :
    reindex a b A * reindex b c B = reindex a c (A * B) :=
  reindexLinearEquiv_mul ℂ ℂ a b c A B

omit [Fintype n] [Fintype X] [DecidableEq d] [DecidableEq Y] in
private theorem retag_iso (e : n ≃ X) (f : d ≃ Y) {T : Matrix d n ℂ} (hT : Tᴴ * T = 1) :
    (reindex f e T)ᴴ * reindex f e T = 1 := by
  rw [conjTranspose_reindex, retag_mul, hT]
  exact reindexLinearEquiv_one ℂ ℂ e

omit [DecidableEq X] in
private theorem retag_pad (e : n ≃ X) (f : d ≃ Y) (T : Matrix d n ℂ) (hT : Tᴴ * T = 1)
    (W : unitaryGroup n ℂ) :
    reindex f f (Correction.pad T hT W).val =
      reindex f e T * reindex e e W.val * (reindex f e T)ᴴ +
        (1 - reindex f e T * (reindex f e T)ᴴ) := by
  rw [Correction.pad_val, conjTranspose_reindex, retag_mul, retag_mul, retag_mul]
  change reindexAlgEquiv ℂ ℂ f (_ + (_ - _)) = _
  rw [map_add, map_sub, map_one]
  rfl

private theorem conjugate_pad (Z : unitaryGroup Y ℂ) (V : unitaryGroup X ℂ)
    (L R : Matrix Y X ℂ) (h : Z.val * L = R * V.val) (B : Matrix X X ℂ) :
    Z.val * (L * B * Lᴴ + (1 - L * Lᴴ)) * Z.valᴴ =
      R * (V.val * B * V.valᴴ) * Rᴴ + (1 - R * Rᴴ) := by
  have hz : Z.val * Z.valᴴ = 1 := Z.property.2
  have hv : V.val * V.valᴴ = 1 := V.property.2
  have h' : Lᴴ * Z.valᴴ = V.valᴴ * Rᴴ := by
    rw [← conjTranspose_mul, h, conjTranspose_mul]
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul,
    hz, ← Matrix.mul_assoc Z.val (L * B), ← Matrix.mul_assoc Z.val L,
    ← Matrix.mul_assoc Z.val L, h, Matrix.mul_assoc _ Lᴴ, Matrix.mul_assoc _ Lᴴ, h',
    Matrix.mul_assoc R V.val (V.valᴴ * Rᴴ), ← Matrix.mul_assoc V.val, hv, Matrix.one_mul]
  simp only [Matrix.mul_assoc]

end Transport

variable {n d A : Type} [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]
  [Fintype A] [DecidableEq A] {r : A → ℕ}

theorem extend (e : n ≃ Atom.Pt r) (V : Atom.U r)
    (T : Matrix d n ℂ) (hT : Tᴴ * T = 1) (k : ℕ)
    (hk : Fintype.card d = Fintype.card n + k) :
    ∃ (e' : d ≃ Atom.Pt (Atom.extend r k)) (V' : Atom.U (Atom.extend r k)),
      ∀ W : unitaryGroup n ℂ, map e' V' (Correction.pad T hT W) =
        Correction.pad (Atom.includeOld r k) (Atom.includeOld_iso r k) (map e V W) := by
  let e' : d ≃ Atom.Pt (Atom.extend r k) := Fintype.equivOfCardEq
    (by rw [Atom.card_extend, hk, Fintype.card_congr e])
  let L := reindex e' e T
  have hl : Lᴴ * L = 1 := retag_iso e e' hT
  have hv : V.val * V.valᴴ = 1 := V.property.2
  have hv' : V.valᴴ * V.val = 1 := V.property.1
  have ha : (L * V.valᴴ)ᴴ * (L * V.valᴴ) = 1 := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Lᴴ, hl, Matrix.one_mul, hv]
  obtain ⟨Z,hz⟩ := unitary_of_columns _ ha _ (Atom.old_injective r k)
  have he : Z.val * Atom.includeOld r k = L * V.valᴴ := by
    ext i j
    rw [Atom.mul_includeOld]
    exact hz i j
  have hZ : Z.valᴴ * Z.val = 1 := Z.property.1
  have hh : (Z⁻¹).val * L = Atom.includeOld r k * V.val := by
    change Z.valᴴ * L = _
    calc
      _ = Z.valᴴ * ((L * V.valᴴ) * V.val) := by rw [Matrix.mul_assoc L, hv', Matrix.mul_one]
      _ = _ := by rw [← he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hZ, Matrix.one_mul]
  refine ⟨e',Z⁻¹,fun W => Subtype.ext ?_⟩
  rw [map_val, retag_pad e e', Correction.pad_val, map_val]
  exact conjugate_pad Z⁻¹ V L _ hh _

end LinearTest.Frame

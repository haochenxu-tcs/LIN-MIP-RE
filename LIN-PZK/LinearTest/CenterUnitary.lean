import LinearTest.CenterCore

/-!
# Commutation with the unitary group of a matrix subalgebra (P L.2)

Diagonalize a single Hermitian element at a time. Interpolation inside the
algebra gives all signs on its eigenspaces. Commutation with these signs
forces the off-block entries to vanish.
-/
noncomputable section
namespace LinearTest.Center
open Matrix Atom
open scoped Matrix

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

private theorem injective_change (e : X ≃ Y) (V : unitaryGroup Y ℂ) :
    Function.Injective (Frame.change e V) := by
  intro M N h
  change V.val * reindex e e M * V.valᴴ = V.val * reindex e e N * V.valᴴ at h
  have hu : V.valᴴ * V.val = 1 := V.property.1
  have hh := congrArg (fun B => V.valᴴ * (B * V.val)) h
  simp only [Matrix.mul_assoc _ V.valᴴ, hu, Matrix.mul_one, ← Matrix.mul_assoc V.valᴴ,
    Matrix.one_mul] at hh
  exact (reindexAlgEquiv ℂ ℂ e).injective hh

private theorem diagonal_comm {r : Y → ℕ} (M : Matrix (Pt r) (Pt r) ℂ)
    (h : ∀ s : Y → Bool, Commute M (diagA r (signs s))) (f : Y → ℂ) :
    Commute M (diagA r f) := by
  change M * diagA r f = diagA r f * M
  ext x y
  rw [diagA, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hxy : x.1 = y.1
  · rw [hxy, mul_comm]
  let s : Y → Bool := fun a => decide (x.1 = a)
  have he := congrArg (fun N : Matrix (Pt r) (Pt r) ℂ => N x y) (h s).eq
  simp only [diagA, Matrix.mul_diagonal, Matrix.diagonal_mul] at he
  rw [mul_comm (signs s x.1), ← sub_eq_zero, ← mul_sub] at he
  have hne : signs s y.1 - signs s x.1 ≠ 0 := by norm_num [signs,s,hxy]
  rw [(mul_eq_zero.mp he).resolve_right hne, zero_mul, mul_zero]

variable (C : Subalgebra ℂ (Matrix X X ℂ)) (M : Matrix X X ℂ)

private theorem commute_hermitian
    (h : ∀ U : unitaryGroup X ℂ, U.val ∈ C → Commute M U.val)
    (B : Matrix X X ℂ) (hb : B ∈ C) (hs : B.IsHermitian) : Commute M B := by
  obtain ⟨A,ft,de,r,e,V,f,_,hsep,he⟩ := Frame.simultaneous (fun _ : Unit => B)
    (fun _ => hs) (fun _ _ => Commute.refl _)
  let D := Frame.change e V
  have hD : Function.Injective D := injective_change e V
  have hd (j : Unit) : D B = diagA r (f j) := he j
  have hm (g : A → ℂ) : diagA r g ∈ C.map D :=
    Frame.diag_mem r _ f hsep (fun j => Subalgebra.mem_map.mpr ⟨B,hb,hd j⟩) g
  apply hD
  rw [map_mul,map_mul,hd ()]
  apply diagonal_comm
  intro s
  let U := (Frame.map e V).symm (signU r s)
  have hu : D U.val = diagA r (signs s) :=
    congrArg Subtype.val ((Frame.map e V).apply_symm_apply (signU r s))
  obtain ⟨B',hb',he'⟩ := Subalgebra.mem_map.mp (hm (signs s))
  have hU : U.val ∈ C := (hD (he'.trans hu.symm)) ▸ hb'
  rw [← hu]
  exact (h U hU).map D

/-- Commuting with every unitary of the star-closed subalgebra implies
commuting with the entire subalgebra, without a block decomposition. -/
theorem commute_of_unitaries (hstar : ∀ B ∈ C, Bᴴ ∈ C)
    (h : ∀ U : unitaryGroup X ℂ, U.val ∈ C → Commute M U.val) :
    ∀ B ∈ C, Commute M B := by
  intro B hb
  have hu := commute_hermitian C M h (B + Bᴴ) (C.add_mem hb (hstar _ hb))
    (by rw [IsHermitian,conjTranspose_add,conjTranspose_conjTranspose,add_comm])
  have hv := commute_hermitian C M h (Complex.I • (B - Bᴴ))
    (C.smul_mem (C.sub_mem hb (hstar _ hb)) _)
    (by rw [IsHermitian,conjTranspose_smul,Complex.star_def,Complex.conj_I,
      conjTranspose_sub,conjTranspose_conjTranspose,neg_smul,← smul_neg,neg_sub])
  have he : B = (2 : ℂ)⁻¹ • ((B + Bᴴ) - Complex.I • (Complex.I • (B - Bᴴ))) := by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, add_add_sub_cancel,
      ← two_smul ℂ, inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]
  rw [he]
  exact (hu.sub_right (hv.smul_right _)).smul_right _

end LinearTest.Center

import LinearTest.JointFrame

/-!
# Exact coordinates of an arbitrary commutative star-closed matrix algebra

Finite interpolation gives every atom projection in the algebra. Thus
the full family of signs in the matrix rounding tests is available.
-/
noncomputable section
namespace LinearTest.Frame
open Matrix Atom Finset
open scoped Matrix

variable {I A X Y : Type} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y]

theorem diag_mem (r : A → ℕ) (Z : Subalgebra ℂ (Matrix (Pt r) (Pt r) ℂ))
    (f : I → A → ℂ) (hs : Function.Injective (fun a i => f i a))
    (hf : ∀ i, diagA r (f i) ∈ Z) (g : A → ℂ) : diagA r g ∈ Z := by
  have partialIndicator (a : A) (S : Finset A) (ha : a ∉ S) :
      ∃ t : A → ℂ, diagA r t ∈ Z ∧ t a = 1 ∧ ∀ b ∈ S, t b = 0 := by
    induction S using Finset.induction with
    | empty =>
      exact ⟨fun _ => 1,by rw [diagA,diagonal_one]; exact Z.one_mem,rfl,by simp⟩
    | @insert b S _ ih =>
      obtain ⟨hab,ha⟩ := not_or.mp (mt Finset.mem_insert.mpr ha)
      obtain ⟨t,ht,h₁,h₀⟩ := ih ha
      obtain ⟨i,hi⟩ := Function.ne_iff.mp (mt (@hs a b) hab)
      change f i a ≠ f i b at hi
      let v := fun c => (f i a - f i b)⁻¹ * (f i c - f i b)
      have hv : diagA r v ∈ Z := by
        have h := Z.smul_mem (Z.sub_mem (hf i) (Z.smul_mem Z.one_mem (f i b)))
          (f i a - f i b)⁻¹
        unfold diagA at h
        rw [← diagonal_one,← diagonal_smul,diagonal_sub,← diagonal_smul] at h
        simpa [diagA,v,Pi.smul_def] using h
      refine ⟨fun c => t c * v c,?_,?_,?_⟩
      · have h := Z.mul_mem ht hv
        simp only [diagA,diagonal_mul_diagonal] at h
        exact h
      · change t a * v a = 1
        rw [h₁,one_mul]
        exact inv_mul_cancel₀ (sub_ne_zero.mpr hi)
      · intro c hc
        rcases Finset.mem_insert.mp hc with rfl | hc
        · simp [v]
        · simp [h₀ _ hc]
  have hsng (a : A) : diagA r (Pi.single a (1 : ℂ)) ∈ Z := by
    obtain ⟨t,ht,ht₁,ht₀⟩ := partialIndicator a (univ.erase a) (by simp)
    have he : t = Pi.single a 1 := by
      funext b
      by_cases hb : b = a
      · subst b; simpa using ht₁
      · rw [ht₀ _ (mem_erase.mpr ⟨hb,mem_univ _⟩),Pi.single_eq_of_ne hb]
    rwa [← he]
  have he : diagA r g = ∑ a, g a • diagA r (Pi.single a (1 : ℂ)) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [diagA,Matrix.sum_apply,Pi.single_apply]
    · simp [diagA,Matrix.sum_apply,diagonal_apply_ne _ h]
  rw [he]
  exact Z.sum_mem fun a _ => Z.smul_mem (hsng a) _

private def conjugation (V : unitaryGroup Y ℂ) :
    Matrix Y Y ℂ →ₐ[ℂ] Matrix Y Y ℂ where
  toFun M := V.val * M * V.valᴴ
  map_add' M N := by rw [Matrix.mul_add,Matrix.add_mul]
  map_zero' := by simp
  map_one' := by rw [Matrix.mul_one]; exact V.property.2
  map_mul' M N := by
    have hu : V.valᴴ * V.val = 1 := V.property.1
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V.valᴴ,hu,Matrix.one_mul]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
      show V.val * V.valᴴ = 1 from V.property.2]

def change (e : X ≃ Y) (V : unitaryGroup Y ℂ) :
    Matrix X X ℂ →ₐ[ℂ] Matrix Y Y ℂ :=
  (conjugation V).comp (reindexAlgEquiv ℂ ℂ e).toAlgHom

theorem change_unitary (e : X ≃ Y) (V : unitaryGroup Y ℂ) (W : unitaryGroup X ℂ) :
    change e V W.val = (map e V W).val := rfl

theorem center (Z : Subalgebra ℂ (Matrix X X ℂ))
    (hstar : ∀ M ∈ Z, Mᴴ ∈ Z) (hc : ∀ M ∈ Z, ∀ N ∈ Z, Commute M N) :
    ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (r : A → ℕ) (e : X ≃ Pt r)
      (V : U r), (∀ a, 0 < r a) ∧
      ∀ B, B ∈ Z.map (change e V) ↔ ∃ f : A → ℂ, B = diagA r f := by
  let H := {M : Matrix X X ℂ // M ∈ Z ∧ M.IsHermitian}
  obtain ⟨A,ft,de,r,e,V,f,hr,hsep,he⟩ := simultaneous (fun i : H => i.val)
    (fun i => i.property.2) (fun i j => hc i.val i.property.1 j.val j.property.1)
  have hd (i : H) : change e V i.val = diagA r (f i) := he i
  refine ⟨A,ft,de,r,e,V,hr,?_⟩
  intro B
  constructor
  · intro hB
    obtain ⟨M,hM,rfl⟩ := Subalgebra.mem_map.mp hB
    let u : H := ⟨M + Mᴴ,Z.add_mem hM (hstar M hM),by
      rw [IsHermitian,conjTranspose_add,conjTranspose_conjTranspose,add_comm]⟩
    let v : H := ⟨Complex.I • (M - Mᴴ), Z.smul_mem (Z.sub_mem hM (hstar M hM)) _,by
      rw [IsHermitian,conjTranspose_smul,Complex.star_def,Complex.conj_I,
        conjTranspose_sub,conjTranspose_conjTranspose,neg_smul,← smul_neg,neg_sub]⟩
    have hm : M = (2 : ℂ)⁻¹ • (u.val - Complex.I • v.val) := by
      change M = (2 : ℂ)⁻¹ • (M + Mᴴ - Complex.I • Complex.I • (M - Mᴴ))
      rw [smul_smul,Complex.I_mul_I,neg_one_smul,sub_neg_eq_add,add_add_sub_cancel,
        ← two_smul ℂ,inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]
    refine ⟨fun a => (2 : ℂ)⁻¹ * (f u a - Complex.I * f v a),?_⟩
    rw [hm,map_smul,map_sub,map_smul,hd,hd]
    simp only [diagA,← diagonal_smul,diagonal_sub]
    rfl
  · rintro ⟨g,rfl⟩
    exact diag_mem r _ f hsep
      (fun i => Subalgebra.mem_map.mpr ⟨i.val,i.property.1,hd i⟩) g

end LinearTest.Frame

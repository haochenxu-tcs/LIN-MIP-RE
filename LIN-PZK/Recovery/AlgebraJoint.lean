import Recovery.AlgebraOffBlock
import LinearTest.JointFrame

/-! # A spectral basis adapted to all blocks of a partition -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger
open scoped Matrix ComplexOrder

variable {n I : Type} [Fintype n] [DecidableEq n] [Fintype I]

theorem joint_spectral {J : Type} (X : J → Matrix n n ℂ)
    (hh : ∀ j, (X j).IsHermitian) (hc : ∀ i j, Commute (X i) (X j)) :
    ∃ (U : unitaryGroup n ℂ) (t : J → n → ℂ), ∀ j, X j = spectral U (t j) := by
  obtain ⟨A,ft,de,r,e,V,f,_,_,h⟩ := Frame.simultaneous X hh hc
  let U := Frame.map e.symm 1 V⁻¹
  have hu : U.val = reindex e.symm e.symm V.valᴴ := by
    unfold U
    rw [Frame.map_val]
    simp
    rfl
  refine ⟨U,fun j i => f j (e i).1,fun j => ?_⟩
  let R := reindexAlgEquiv ℂ ℂ e.symm
  have hd : diagonal (fun i => f j (e i).1) = R (Atom.diagA r (f j)) := by
    ext i k
    by_cases hi : i = k <;> simp [R,Atom.diagA,hi,reindex_apply,diagonal_apply]
  have ht : V.valᴴ * (Atom.diagA r (f j)) * V.val = reindex e e (X j) := by
    rw [← h j,← Matrix.mul_assoc,← Matrix.mul_assoc,
      show V.valᴴ*V.val=1 from V.property.1,Matrix.one_mul,Matrix.mul_assoc,
      show V.valᴴ*V.val=1 from V.property.1,Matrix.mul_one]
  rw [spectral,hu,conjTranspose_reindex,conjTranspose_conjTranspose,hd]
  change X j = R V.valᴴ * R (Atom.diagA r (f j)) * R V.val
  rw [← map_mul,← map_mul,ht]
  ext i k
  simp [R,reindex_apply]

theorem spectral_comm (U : unitaryGroup n ℂ) (x y : n → ℂ) :
    Commute (spectral U x) (spectral U y) := by
  show _ * _ = _ * _
  rw [spectral_mul,spectral_mul]
  exact congrArg (spectral U) (funext fun i => mul_comm _ _)

omit [DecidableEq n] in
theorem compress_right (E : I → Matrix n n ℂ) (he : ∀ i, Projection (E i))
    (ho : ∀ i j, i ≠ j → E i * E j = 0) (P : Matrix n n ℂ) (i : I) :
    compress E P * E i = E i*P*E i := by
  classical
  rw [compress,Matrix.sum_mul,sum_eq_single i]
  · rw [Matrix.mul_assoc,(he i).square]
  · intro j _ h
    rw [Matrix.mul_assoc,ho j i h,Matrix.mul_zero]
  · exact fun h => False.elim (h (mem_univ _))

omit [DecidableEq n] in
theorem compress_herm (E : I → Matrix n n ℂ) (he : ∀ i, Projection (E i))
    {P : Matrix n n ℂ} (hp : Projection P) :
    (compress E P)ᴴ = compress E P := by
  rw [compress,conjTranspose_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [conjTranspose_mul,conjTranspose_mul,(he i).herm,hp.herm,Matrix.mul_assoc]

theorem compress_basis (E : I → Matrix n n ℂ) (he : ∀ i, Projection (E i))
    (ho : ∀ i j, i ≠ j → E i * E j = 0) (hu : ∑ i, E i = 1)
    {P : Matrix n n ℂ} (hp : Projection P) :
    ∃ U : unitaryGroup n ℂ,
      compress E P = diagOp U (fun i => (atom U i * P).trace.re) ∧
      ∀ (S : Finset n) i, Commute (cutProj U S) (E i) := by
  have hA := compress_herm E he hp
  have hC (i : I) : Commute (compress E P) (E i) := by
    have h := compress_right E he ho P i
    have h' := congrArg conjTranspose h
    rw [conjTranspose_mul,hA,(he i).herm,conjTranspose_mul,
      conjTranspose_mul,(he i).herm,hp.herm,← Matrix.mul_assoc] at h'
    exact h.trans h'.symm
  let X : Option I → Matrix n n ℂ := fun j => j.elim (compress E P) E
  have hX : ∀ j, (X j).IsHermitian := by
    rintro (_|j)
    · exact hA
    · exact (he j).herm
  have hcomm : ∀ i j, Commute (X i) (X j) := by
    rintro (_|i) (_|j)
    · exact Commute.refl _
    · exact hC _
    · exact (hC _).symm
    by_cases h : i = j
    · subst j;exact Commute.refl _
    · exact (ho i j h).trans (ho j i (Ne.symm h)).symm
  obtain ⟨U,t,ht⟩ := joint_spectral X hX hcomm
  have h0 : compress E P = spectral U (t none) := ht none
  have h1 (S : Finset n) (i : I) : Commute (cutProj U S) (E i) := by
    rw [show E i = spectral U (t (some i)) from ht (some i)]
    exact spectral_comm U _ _
  refine ⟨U,?_,h1⟩
  rw [h0]
  apply congrArg (spectral U)
  funext j
  have hentry : (atom U j * compress E P).trace = t none j := by
    rw [h0,atom,cutProj,spectral_mul,spectral_trace]
    simp [ite_mul]
  have hsame : (atom U j * compress E P).trace = (atom U j * P).trace := by
    rw [compress,Matrix.mul_sum,trace_sum]
    calc
      _ = ∑ i, (E i * (atom U j * P)).trace := by
        refine sum_congr rfl fun i _ => ?_
        rw [← Matrix.mul_assoc,← Matrix.mul_assoc,
          show atom U j * E i = E i * atom U j from (h1 {j} i).eq,trace_mul_comm _ (E i)]
        simp only [← Matrix.mul_assoc,(he i).square]
      _ = _ := by rw [← trace_sum,← Matrix.sum_mul,hu,Matrix.one_mul]
  have hreal : star (atom U j * P).trace = (atom U j * P).trace := by
    rw [← trace_conjTranspose,conjTranspose_mul,hp.herm,atom_herm,trace_mul_comm]
  have hi : (atom U j * P).trace.im = 0 := by
    rw [Complex.star_def] at hreal
    have him := congrArg Complex.im hreal
    rw [Complex.conj_im] at him
    linarith only [him]
  rw [← hentry,hsame]
  exact Complex.ext (by simp) (by simp [hi])

end LinearTest.Internal.Improvement

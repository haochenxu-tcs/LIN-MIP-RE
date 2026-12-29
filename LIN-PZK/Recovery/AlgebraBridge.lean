import Recovery.AlgebraLow
import Recovery.AlgebraReduce
import Recovery.AlgebraLarge
import Recovery.AlgebraImprovement

/-! # Converting the finite estimates to common quantities

For a sum of orthogonal projections the spectral deficiency reduces
exactly to a complementary trace. The energies used in the projection
improvement and orthogonalization arguments have the same normalization.
-/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger
open scoped Matrix ComplexOrder
variable {n J I : Type} [Fintype n] [DecidableEq n] [Fintype J] [Nonempty J]
  [Fintype I]

theorem defect_eq_energy (u : J → unitaryGroup n ℂ) (X : Matrix n n ℂ) :
    defect u u X = normalizedEnergy u X := by
  rw [defect_raw,← boundary_raw,normalizedEnergy_eq]
  rfl

theorem total_eq_energy (u : J → unitaryGroup n ℂ) (V : I → Matrix n n ℂ) :
    totalDefect u V = ∑ i, normalizedEnergy u (V i) :=
  sum_congr rfl fun _ _ => defect_eq_energy _ _

theorem deficiency_projection {P : Matrix n n ℂ} (hp : Projection P) :
    deficiency hp.pos = (1-P).trace.re := by
  let U := hp.pos.isHermitian.eigenvectorUnitary
  let t := hp.pos.isHermitian.eigenvalues
  have he : P = diagOp U t := hp.pos.isHermitian.spectral_theorem
  have ht : (1-P).trace.re = ∑ i, (1-t i) := by
    rw [he,← diag_one U,diag_sub,diag_trace]
  rw [ht,deficiency]
  apply sum_congr rfl
  intro i _
  change (max 0 (1-Real.sqrt (t i)))^2=1-t i
  have h1 : atom U i * P = t i • atom U i := by rw [he,diagonal_action]
  have h2 := congrArg (fun Z => (atom U i * Z).trace.re) hp.square
  dsimp only at h2
  rw [← Matrix.mul_assoc,h1,Matrix.smul_mul,h1,trace_smul,trace_smul,atom_trace,
    Complex.smul_re,Complex.smul_re,Complex.one_re,smul_eq_mul,smul_eq_mul,mul_one] at h2
  by_cases hi : t i = 0
  · simp [hi]
  · have hx : t i = 1 := mul_left_cancel₀ hi (h2.trans (mul_one _).symm)
    simp [hx]

theorem orthogonalize_spectral [DecidableEq I] {q : I → Matrix n n ℂ}
    (hq : ∀ i, Projection (q i))
    (hsize : (∑ i, (q i).trace.re) ≤ 3 * Fintype.card n)
    (u : J → unitaryGroup n ℂ) {s : ℝ} (hs : (∑ i, normalizedEnergy u (q i)) ≤ s)
    (hu : s < 1) :
    ∃ (V : I → Matrix n n ℂ) (hV : Orthogonalizes q V),
      deficiency hV.total.pos ≤ deficiency (positive_sum hq) +
        3 / Real.sqrt (Real.log (1/s)/48) * Fintype.card n ∧
      (∑ i, normalizedEnergy u (V i)) ≤ 108 / Real.sqrt (Real.log (1/s)/48) ∧
      (∑ i, normalizedEnergy u (initialProj V i)) ≤ 432 / Real.sqrt (Real.log (1/s)/48) := by
  rw [← total_eq_energy] at hs
  obtain ⟨V,hV,hd,he,hp⟩ := orthogonalize_any hq hsize u hs hu
  exact ⟨V,hV,(deficiency_projection hV.total).le.trans hd,
    (total_eq_energy u V).symm.le.trans he,
    (total_eq_energy u (initialProj V)).symm.le.trans hp⟩

/-- ALT (3.15) and (3.16), followed by (4.11) and the reducing tuple
constructed at the start of the third step of Theorem 4.3. No scalar gap
for the new tuple is asserted. -/
theorem corrected_reducing {k : ℕ} {f : ℕ → Matrix n n ℂ} {η : ℝ}
    (u : J → unitaryGroup n ℂ)
    (hf : ∀ i < k+1, Projection (f i))
    (hsize : (stack f (k+1)).trace.re ≤ 3 * Fintype.card n)
    (hp : 0 < η) (hs : η ≤ 1/32)
    (henergy : (∑ i ∈ range (k+1), boundary u (f i)) ≤
      Real.exp (-(η^4)⁻¹) * Fintype.card n)
    (hlow : (f 0).trace.re + lowCount (stack_proj hf) η ≤ η * Fintype.card n) :
    ∃ (V : Fin k → Matrix n n ℂ) (w : J → unitaryGroup n ℂ),
      (∀ i, Projection (initialProj V i)) ∧
      (∀ i, Projection (V i * (V i)ᴴ)) ∧
      (∀ i j, i ≠ j → initialProj V i * initialProj V j = 0) ∧
      (∀ i, (initialProj V i).rank ≤ (f (i.val+1)).rank) ∧
      totalDefect u V ≤ 3456 * η^2 ∧
      totalDefect u (initialProj V) ≤ 13824 * η^2 ∧
      (∑ i : Fin k, (stack f (i.val+1) * stack f (i.val+1) *
        (V i * (V i)ᴴ)).trace.re) ≤ 3*η * Fintype.card n ∧
      Projection (1-∑ i, initialProj V i) ∧
      (1-∑ i, initialProj V i).trace.re ≤ 11*η * Fintype.card n ∧
      (∀ j i, Commute (w j).val (initialProj V i)) ∧
      (∀ j, Commute (w j).val (1-∑ i, initialProj V i)) ∧
      defect u w 1 ≤ 27648 * η^2 ∧
      ∀ κ : ℝ, 0 < κ →
        (∑ i : Fin k, ((1-lowProjection (before_pos hf i) (κ/512)) *
          (V i * (V i)ᴴ)).trace.re) ≤ 3*η * Fintype.card n / (κ/512)^2 := by
  obtain ⟨V,hi,ht,ho,hr,hV,hP,hq,h0,htr⟩ := corrected_family u hf hsize hp hs henergy hlow
  obtain ⟨w,hw,hw0,hd⟩ := reduce_family u hi ho
  exact ⟨V,w,hi,ht,ho,hr,hV,hP,hq,h0,htr,hw,hw0,by linarith only [hd,hP],
    fun _ hκ => outside_low hf ht hκ hq⟩

end LinearTest.Internal.Improvement

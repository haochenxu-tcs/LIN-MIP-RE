import Recovery.AlgebraSpectral
import Recovery.AlgebraSupport
import Recovery.AlgebraKernel

/-! # Selection of a projection from a positive contraction -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger
open scoped Matrix ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
  {X : Matrix n n ℂ} {g : ℝ}

def diagOp (U : unitaryGroup n ℂ) (t : n → ℝ) := spectral U (fun i => (t i : ℂ))

theorem diag_sub (U : unitaryGroup n ℂ) (t v : n → ℝ) :
    diagOp U t - diagOp U v = diagOp U (fun i => t i - v i) := by
  simp only [diagOp,spectral_sum,Complex.ofReal_sub,sub_smul,sum_sub_distrib]

theorem diag_add (U : unitaryGroup n ℂ) (t v : n → ℝ) :
    diagOp U t + diagOp U v = diagOp U (fun i => t i + v i) := by
  simp only [diagOp,spectral_sum,Complex.ofReal_add,add_smul,sum_add_distrib]

theorem diag_smul (U : unitaryGroup n ℂ) (c : ℝ) (t : n → ℝ) :
    c • diagOp U t = diagOp U (fun i => c * t i) := by
  simp only [diagOp,spectral_sum,Complex.ofReal_mul,smul_sum,← Complex.coe_smul,smul_smul]

theorem diag_one (U : unitaryGroup n ℂ) :
    diagOp U (fun _ => 1) = 1 := by
  simp [diagOp,spectral_sum,atom_all]

theorem diag_cut (U : unitaryGroup n ℂ) (S : Finset n) :
    cutProj U S = diagOp U (ind S) := by
  apply congrArg (spectral U)
  funext i
  by_cases hi : i ∈ S <;> simp [ind,hi]

theorem diag_pos (U : unitaryGroup n ℂ) {t : n → ℝ} (ht : ∀ i, 0 ≤ t i) :
    (diagOp U t).PosSemidef := by
  apply PosSemidef.mul_mul_conjTranspose_same
  apply PosSemidef.diagonal
  exact fun i => Complex.zero_le_real.mpr (ht i)

theorem diag_rank (U : unitaryGroup n ℂ) (t : n → ℝ) :
    (diagOp U t).rank = (supp t).card := by
  classical
  unfold diagOp spectral
  rw [rank_mul_eq_left_of_isUnit_det U.valᴴ _ (UnitaryGroup.det_isUnit U⁻¹),
    rank_mul_eq_right_of_isUnit_det _ _ (UnitaryGroup.det_isUnit U),rank_diagonal,
    Fintype.card_subtype]
  simp [supp]

theorem diag_entry (U : unitaryGroup n ℂ) (t : n → ℝ) (i : n) :
    (atom U i * diagOp U t).trace.re = t i := by
  rw [atom,cutProj,diagOp,spectral_mul,spectral_trace]
  simp [ite_mul]

theorem spectral_unit_interval (U : unitaryGroup n ℂ) (t : n → ℝ)
    (hx : (1-diagOp U t).PosSemidef) (i : n) : t i ≤ 1 := by
  have h := tr_prod_pos (atom_positive U i) hx
  rw [Matrix.mul_sub,Matrix.mul_one,trace_sub,atom_trace,Complex.sub_re,
    Complex.one_re,diag_entry] at h
  exact sub_nonneg.mp h

theorem support_cut (hh : Channel H)
    (hx : X.PosSemidef) (hu : (1-X).PosSemidef) (hg : 0 < g) :
    ∃ Q L : Matrix n n ℂ, Projection Q ∧ Q.rank ≤ X.rank ∧
      g^4 * Cheeger.energy H Q ≤ Cheeger.energy H X + g^6/4 * X.rank ∧
      (X-g•Q).PosSemidef ∧ L.PosSemidef ∧
      (Q+L-X).PosSemidef ∧ L.trace.re ≤ 2*g * X.rank := by
  let U := hx.isHermitian.eigenvectorUnitary
  let t := hx.isHermitian.eigenvalues
  have he : X = diagOp U t := hx.isHermitian.spectral_theorem
  have hr : X.rank = (supp t).card := by rw [he,diag_rank]
  have ht : ∀ i, 0 ≤ t i := hx.eigenvalues_nonneg
  have ht' := spectral_unit_interval U t (he ▸ hu)
  obtain ⟨S,h1,h2,hw⟩ := support_bound (weight_nonneg U hh) (weight_symm U hh)
    (weight_row U hh) t hg
  let L := (2*g) • cutProj U (supp t)
  refine ⟨cutProj U S,L,⟨(cut_herm U S).eq,cut_sq U S⟩,?_,?_,?_,?_,?_,?_⟩
  · rw [cut_rank,hr]
    apply card_le_card
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(hg.trans_le (h1 i hi)).ne'⟩
  · rw [channel_energy hh U (ind S) (cut_herm U S) (diag_cut U S),
      channel_energy hh U t hx.isHermitian he,hr]
    exact hw
  · rw [he,diag_cut,diag_smul,diag_sub]
    apply diag_pos
    intro i
    by_cases hi : i ∈ S
    · simpa [ind,hi] using sub_nonneg.mpr (h1 i hi)
    · simpa [ind,hi] using ht i
  · exact scale_pos (by positivity : 0 ≤ 2*g)
      (Projection.pos ⟨(cut_herm U _).eq,cut_sq U _⟩)
  · unfold L
    rw [he,diag_cut,diag_cut,diag_smul,diag_add,diag_sub]
    apply diag_pos
    intro i
    by_cases hi : i ∈ S
    · have hm : i ∈ supp t := mem_filter.mpr ⟨mem_univ _,(hg.trans_le (h1 i hi)).ne'⟩
      simp only [ind,if_pos hi,if_pos hm]
      linarith only [ht' i,hg]
    by_cases hz : t i = 0
    · simp [ind,supp,hz,hi]
    · simpa [ind,supp,hi,hz] using sub_nonneg.mpr (h2 i hi)
  · rw [hr]
    unfold L
    rw [trace_smul,Complex.smul_re,smul_eq_mul]
    have he' : (cutProj U (supp t)).trace.re = ((supp t).card : ℝ) := by
      rw [cutProj,spectral_trace,sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,mul_one,
        Complex.natCast_re]
    rw [he']

end LinearTest.Internal.Improvement

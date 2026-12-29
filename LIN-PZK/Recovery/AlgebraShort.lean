import Recovery.AlgebraClipBound
import Recovery.AlgebraSelection

/-! # Trace coverage of a spectral cutoff -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {m n : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  {P K T L : Matrix m m ℂ} {a : ℝ}

theorem tr_below_one (hp : Projection P) : P.trace.re ≤ Fintype.card m := by
  have h := (hp.sub Projection.one (Matrix.mul_one P)).tr_nonneg
  rw [trace_sub,trace_one,Complex.sub_re,Complex.natCast_re] at h
  exact sub_nonneg.mp h

theorem traced_upper (hp : Projection P) (hl : L.PosSemidef) :
    (P * L).trace.re ≤ L.trace.re := by
  have h := tr_prod_pos (hp.sub Projection.one (Matrix.mul_one P)).pos hl
  rw [Matrix.sub_mul,Matrix.one_mul,trace_sub,Complex.sub_re] at h
  exact sub_nonneg.mp h

theorem cutoff_loss (hp : Projection P) (ht : T.PosSemidef)
    (hk : Kᴴ=K) (hs : K*K=T) (hl : L.PosSemidef) (hc : (P+L-T).PosSemidef)
    (ha : 0 < a) (hb : L.trace.re ≤ 2*a^2 * Fintype.card m) :
    (1-P).trace.re ≤ ((1-K)*(1-K)).trace.re + 3*a * Fintype.card m := by
  let D := 1-P
  have hd : Projection D := hp.sub Projection.one (Matrix.mul_one P)
  have hdp : D*P=0 := by unfold D; rw [Matrix.sub_mul,Matrix.one_mul,hp.square,sub_self]
  have h1 := tr_prod_pos hd.pos hc
  rw [Matrix.mul_sub,Matrix.mul_add,hdp,zero_add,trace_sub,Complex.sub_re] at h1
  have h2 := tr_prod_pos hd.pos ht
  have h3 : (D*T).trace.re ≤ 2*a^2 * Fintype.card m :=
    (sub_nonneg.mp h1).trans ((traced_upper hd hl).trans hb)
  have hw := posSemidef_conjTranspose_mul_self (1-K)
  rw [conjTranspose_sub,conjTranspose_one,hk] at hw
  change D.trace.re ≤ _
  clear_value D
  have h4 := traced_upper hd hw
  rw [← Matrix.mul_assoc D,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_sub,
    Matrix.mul_one,Matrix.sub_mul D (D*K) K,Matrix.mul_assoc D K K,hs,
    trace_sub,trace_sub,trace_sub,Complex.sub_re,Complex.sub_re,Complex.sub_re] at h4
  have h5 := tr_prod_pos hd.pos (posSemidef_conjTranspose_mul_self (a • (1 : Matrix m m ℂ)-K))
  rw [conjTranspose_sub,conjTranspose_smul,star_trivial,conjTranspose_one,hk,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_sub K,hs] at h5
  simp only [Matrix.mul_sub,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul,
    trace_sub,Complex.sub_re,trace_smul,Complex.smul_re,smul_eq_mul] at h5
  apply le_of_mul_le_mul_left _ ha
  change a * D.trace.re ≤ _
  linarith only [h5,h3,mul_nonneg ha.le h2,
    mul_le_mul_of_nonneg_left h4 ha.le,
    mul_le_mul_of_nonneg_left (tr_below_one hd) (sq_nonneg a)]

theorem restrict_polar {C : Matrix n m ℂ} (hp : Projection P)
    (hh : (Cᴴ*C-a^2 • P).PosSemidef) (ha : 0 < a) :
    ∃ Y : Matrix n m ℂ, Yᴴ*Y=P ∧ Stretch (a⁻¹ • (C*P)) Y := by
  let A := a⁻¹ • (C*P)
  have h1 : A*P=A := by unfold A;rw [Matrix.smul_mul,Matrix.mul_assoc,hp.square]
  have h2 := scale_pos (by positivity : 0 ≤ (a^2)⁻¹)
    (hh.conjTranspose_mul_mul_same P)
  rw [hp.herm,Matrix.mul_sub,Matrix.mul_smul,hp.square,Matrix.sub_mul,Matrix.smul_mul,
    hp.square,smul_sub,smul_smul,inv_mul_cancel₀ (by positivity : a^2 ≠ 0),one_smul] at h2
  have he : (Aᴴ*A-P).PosSemidef := by
    unfold A
    rw [conjTranspose_smul,star_trivial,conjTranspose_mul,hp.herm,Matrix.smul_mul,
      Matrix.mul_smul,smul_smul,← sq,inv_pow]
    simpa only [Matrix.mul_assoc] using h2
  obtain ⟨Y,hY,hy,_⟩ := polar_expansion hp h1 he
  exact ⟨Y,hY,hy⟩

end LinearTest.Internal.Improvement

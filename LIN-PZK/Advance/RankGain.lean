import Recovery.AlgebraBridge

/-! The bounded, strictly increasing trace potential for the greedy iteration. -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup
variable {n J : Type} [Fintype n] [DecidableEq n] [Fintype J] [Nonempty J]
  {S F B R P Q : Matrix n n ℂ} {κ α η : ℝ}

variable {A : Matrix n n ℂ}

theorem rank_inv_corner (hb : Lower 1 B) (hf : Projection F)
    (h : (B - (5:ℝ) • F).PosSemidef) :
    (F - (5:ℝ) • (F * B⁻¹ * F)).PosSemidef := by
  have hi := h.conjTranspose_mul_mul_same B⁻¹
  rw [hb.herm,Matrix.mul_sub,hb.left,Matrix.mul_smul,Matrix.sub_mul,
    Matrix.one_mul,Matrix.smul_mul] at hi
  have ht := hi.mul_mul_conjTranspose_same F
  let K := F * B⁻¹ * F
  have hk : (K - (5:ℝ) • (K*K)).PosSemidef := by
    rw [hf.herm,Matrix.mul_sub,Matrix.mul_smul,Matrix.sub_mul,Matrix.smul_mul] at ht
    unfold K
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc, Matrix.mul_assoc (F*B⁻¹) F F,
      hf.square]
    simpa only [Matrix.mul_assoc] using ht
  have he : Kᴴ=K := by rw [show K=F*B⁻¹*F from rfl,conjTranspose_mul,
    conjTranspose_mul,hf.herm,hb.herm,Matrix.mul_assoc]
  have hK : F*K=K := by unfold K;rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hf.square]
  have hK' : K*F=K := by unfold K;rw [Matrix.mul_assoc,hf.square]
  have hh := posSemidef_conjTranspose_mul_self (F - (5:ℝ) • K)
  rw [conjTranspose_sub,conjTranspose_smul,star_trivial,hf.herm,he,
    Matrix.mul_sub,Matrix.mul_smul,Matrix.sub_mul,Matrix.sub_mul,hf.square,
    Matrix.smul_mul,Matrix.smul_mul,hK,hK'] at hh
  simpa only [sub_add_cancel] using hh.add (scale_pos (by norm_num : (0:ℝ) ≤ 5) hk)

theorem rank_inv_gain (ha : Lower 1 A) (hb : Lower 1 B)
    (h : B=A+(4:ℝ)•F) (hf : Projection F) :
    ((A⁻¹-B⁻¹) - (4/5:ℝ) • (A⁻¹*F*A⁻¹)).PosSemidef := by
  have hi : (B - (5:ℝ) • F).PosSemidef := by
    have hy := ha.lower.add (hf.sub Projection.one (Matrix.mul_one _)).pos
    rw [one_smul,sub_add_sub_cancel] at hy
    rw [h,add_sub_assoc,← sub_smul,show (4:ℝ)-5= -1 by norm_num,neg_smul,
      one_smul,← sub_eq_add_neg]
    exact hy
  have hh := scale_pos (by norm_num : (0:ℝ) ≤ 16/5)
    ((rank_inv_corner hb hf hi).mul_mul_conjTranspose_same A⁻¹)
  rw [ha.herm,Matrix.mul_sub,Matrix.mul_smul,Matrix.sub_mul,Matrix.smul_mul] at hh
  have hu := ha.inv_dist hb h
  have hv := ha.inv_dist' hb h
  conv_rhs at hu => rw [show B⁻¹ = A⁻¹ - (4:ℝ) • (B⁻¹*F*A⁻¹) by rw [← hv,sub_sub_cancel],
    Matrix.mul_sub,Matrix.mul_smul]
  rw [hu]
  simp only [smul_sub,smul_smul,Matrix.mul_assoc] at hh ⊢
  rw [show (16/5:ℝ)*5=4*4 by ring] at hh
  rw [sub_right_comm,← sub_smul,show (4:ℝ)-4/5=16/5 by ring]
  exact hh

def rankArg (S : Matrix n n ℂ) := 1 + (4:ℝ) • S

theorem rank_lower (hs : S.PosSemidef) : Lower 1 (rankArg S) :=
  ⟨zero_lt_one,by simpa [rankArg] using scale_pos (by norm_num : (0:ℝ) ≤ 4) hs⟩

theorem rank_low_inverse (hs : S.PosSemidef) (hk : κ ≤ 1) :
    ((rankArg S)⁻¹ * (rankArg S)⁻¹ - (15/16:ℝ) • lowProjection hs (κ/512)).PosSemidef := by
  let U := hs.isHermitian.eigenvectorUnitary
  let x := hs.isHermitian.eigenvalues
  let E := univ.filter fun i => x i ≤ κ/512
  let t := fun i => 1 + 4*x i
  have he : S = diagOp U x := hs.isHermitian.spectral_theorem
  have hx : ∀ i, 0 ≤ x i := hs.eigenvalues_nonneg
  have ht (i) : 0 < t i := by unfold t; have := hx i; positivity
  have hd : rankArg S * diagOp U (fun i => (t i)⁻¹) = 1 := by
    rw [rankArg,he,← diag_one U,diag_smul,diag_add,diag_mul]
    apply congrArg (diagOp U)
    funext i
    exact mul_inv_cancel₀ (ht i).ne'
  have hi : (rankArg S)⁻¹ = diagOp U (fun i => (t i)⁻¹) := by
    calc
      _ = (rankArg S)⁻¹ * (rankArg S * diagOp U (fun i => (t i)⁻¹)) := by
        rw [hd,Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc,(rank_lower hs).left,Matrix.one_mul]
  change ((rankArg S)⁻¹ * (rankArg S)⁻¹ - (15/16:ℝ) • cutProj U E).PosSemidef
  rw [hi,diag_mul,diag_cut,diag_smul,diag_sub]
  apply diag_pos
  intro i
  by_cases h : x i ≤ κ/512
  · simp only [ind,E,mem_filter,mem_univ,true_and,if_pos h,mul_one]
    have ht' : t i ≤ 129/128 := by unfold t;linarith only [h,hk]
    have h1 := one_div_le_one_div_of_le (ht i) ht'
    rw [one_div,one_div] at h1
    have h2 := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ (129/128)⁻¹) h1
    linarith only [h2]
  · simpa [ind,E,h] using mul_self_nonneg ((t i)⁻¹)

/-- Unnormalized potential, with values in [0,dim]. -/
def rankPot (S : Matrix n n ℂ) : ℝ := Fintype.card n - (rankArg S)⁻¹.trace.re

theorem rankPot_le (hs : S.PosSemidef) : rankPot S ≤ Fintype.card n :=
  sub_le_self _ (tr_pos (rank_lower hs).invpos)

theorem rankPot_pos (hs : S.PosSemidef) : 0 ≤ rankPot S := by
  have ht := tr_pos ((rank_lower hs).upper le_rfl)
  rwa [one_smul,trace_sub,Complex.sub_re,trace_one,Complex.natCast_re] at ht

theorem rankPot_gain (hs : S.PosSemidef) (hk : κ ≤ 1) (hf : Projection F)
    (ho : F.trace.re / 2 ≤ (lowProjection hs (κ/512)*F).trace.re) :
    rankPot S + 3/8 * F.trace.re ≤ rankPot (S+F) := by
  have h := rank_inv_gain (rank_lower hs) (rank_lower (hs.add hf.pos))
    (F:=F) (by rw [rankArg,rankArg,smul_add,add_assoc]) hf
  have ht := tr_pos h
  rw [trace_sub,trace_sub,Complex.sub_re,Complex.sub_re,trace_smul,Complex.smul_re,smul_eq_mul,
    trace_mul_comm _ (rankArg S)⁻¹,← Matrix.mul_assoc] at ht
  have hu := tr_prod_pos (rank_low_inverse hs hk) hf.pos
  rw [Matrix.sub_mul,Matrix.smul_mul,trace_sub,Complex.sub_re,
    trace_smul,Complex.smul_re,smul_eq_mul] at hu
  unfold rankPot
  linarith only [ho,ht,hu]

end LinearTest.Internal.Improvement

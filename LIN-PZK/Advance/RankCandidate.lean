import Advance.RankCompress

/-! Obtaining the next improved projection from a low-boundary candidate. -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup
variable {n J : Type} [Fintype n] [DecidableEq n] [Fintype J] [Nonempty J]
  {S F B R P Q : Matrix n n ℂ} {κ α η : ℝ}

variable [Nonempty n] {u : J → unitaryGroup n ℂ}

theorem Improved.raw_step (h : Improved u κ α R) (hq : Projection Q) (hqr : Q*R=Q)
    (he : boundary u Q ≤ κ * Q.trace.re / 64) :
    ∃ F, Projection F ∧ κ * ‖Q-F‖^2 ≤ 36 * boundary u Q ∧
      Q.trace.re / 3 ≤ F.trace.re ∧ F.trace.re ≤ 5/3 * Q.trace.re ∧
      boundary u F ≤ α * Q.trace.re := by
  have hd : 0 < (Fintype.card n : ℝ) := by positivity
  have he' : normalizedEnergy u Q ≤ κ * mass Q / 64 := by
    rw [normalizedEnergy_eq,mass,← mul_div_assoc,div_right_comm (κ * Q.trace.re)]
    exact div_le_div_of_nonneg_right he hd.le
  obtain ⟨F,hf,h1,h2,h3,h4⟩ := h.2.2 Q hq hqr he'
  rw [delta_sq,normalizedEnergy_eq,← mul_div_assoc,← mul_div_assoc,
    div_le_div_iff_of_pos_right hd] at h1
  rw [mass,mass,div_right_comm,div_le_div_iff_of_pos_right hd] at h2
  rw [mass,mass,← mul_div_assoc,div_le_div_iff_of_pos_right hd] at h3
  rw [normalizedEnergy_eq,mass,← mul_div_assoc,div_le_div_iff_of_pos_right hd] at h4
  exact ⟨F,hf,h1,h2,h3,h4⟩

theorem improved_candidate (hs : S.PosSemidef) (h : Improved u κ α R)
    (hk : 0 < κ) (hk' : κ ≤ 1) (ha : 0 ≤ α)
    (hsr : (S-(1-R)).PosSemidef) (hp : Projection P) (hn : P ≠ 0)
    (hbp : lowProjection hs (κ/512) * P=P) (he : boundary u P ≤ κ * P.trace.re / 1024) :
    ∃ F, Projection F ∧ 1 ≤ F.trace.re ∧ F.rank < 2 * P.rank ∧
      F.trace.re / 2 ≤ (lowProjection hs (κ/512) * F).trace.re ∧
      boundary u F ≤ 3 * α * F.trace.re := by
  have ht := hp.tr_ge_one hn
  obtain ⟨Q,hq,hqr,hl,hm,hd⟩ := rank_compress hs h.1 hsr hp hbp
  have heq : boundary u Q ≤ κ * Q.trace.re / 64 := by
    have hw : κ * P.trace.re ≤ P.trace.re := mul_le_of_le_one_left hp.tr_nonneg hk'
    have hq' : P.trace.re * (1-1/512) ≤ Q.trace.re := by linarith only [hw,hm]
    linarith only [rank_boundary_sub u P Q,he,hd,mul_le_mul_of_nonneg_left hq' hk.le,
      mul_nonneg hk.le hp.tr_nonneg]
  obtain ⟨F,hf,h1,h2,h3,h4⟩ := h.raw_step hq hqr heq
  have hw := mul_le_of_le_one_left hp.tr_nonneg hk'
  refine ⟨F,hf,hf.tr_ge_one ?_,?_,?_,?_⟩
  · intro hz
    rw [hz,trace_zero,Complex.zero_re] at h2
    linarith only [hm,h2,hw,ht]
  · have hh : F.trace.re < 2 * P.trace.re := by linarith only [hl,h3,ht]
    rw [hf.trace_rank,hp.trace_rank] at hh
    exact_mod_cast hh
  · have h5 : ‖Q-F‖^2 ≤ 36/64 * Q.trace.re := by
      apply (mul_le_mul_iff_of_pos_left hk).mp
      linarith only [h1,heq]
    have hpf : ‖P-F‖^2 ≤ P.trace.re := by
      have hu := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub P Q F) 2
      linarith only [hu,sq_nonneg (2*‖P-Q‖-‖Q-F‖/2),hd,h5,hw,hl,ht]
    rw [hp.distance hf] at hpf
    have hb := low_projection hs (κ/512)
    have hm' := tr_prod_pos (hp.sub hb (by
      simpa only [conjTranspose_mul,hp.herm,hb.herm] using congrArg conjTranspose hbp)).pos hf.pos
    rw [Matrix.sub_mul,trace_sub,Complex.sub_re] at hm'
    linarith only [hm',hpf]
  · linarith only [h4,mul_le_mul_of_nonneg_left h2 ha]

/-- Selection of least rank is over the *whole* low corner. -/
def RankCandidate (u : J → unitaryGroup n ℂ) (κ : ℝ) (B P : Matrix n n ℂ) : Prop :=
  Projection P ∧ P ≠ 0 ∧ B * P = P ∧ boundary u P ≤ κ * P.trace.re / 1024

omit [Nonempty n] [Nonempty J] in
theorem rank_minimum (hex : ∃ P, RankCandidate u κ B P) :
    ∃ P, RankCandidate u κ B P ∧ ∀ Q, RankCandidate u κ B Q → P.rank ≤ Q.rank := by
  classical
  have hn : ∃ m : ℕ, ∃ P, RankCandidate u κ B P ∧ P.rank=m := by
    obtain ⟨P,hp⟩ := hex
    exact ⟨P.rank,P,hp,rfl⟩
  obtain ⟨P,hp,he⟩ := Nat.find_spec hn
  exact ⟨P,hp,fun Q hq => he.le.trans (Nat.find_min' hn ⟨Q,hq,rfl⟩)⟩

def RankGap (u : J → unitaryGroup n ℂ) (κ : ℝ) (B : Matrix n n ℂ) (m : ℕ) : Prop :=
  ∀ Q, Projection Q → B*Q=Q → 2*Q.rank ≤ m → κ * Q.trace.re / 1024 ≤ boundary u Q

theorem rank_step (hs : S.PosSemidef) (h : Improved u κ α R)
    (hk : 0 < κ) (hk' : κ ≤ 1) (ha : 0 ≤ α)
    (hsr : (S-(1-R)).PosSemidef) (hex : ∃ P, RankCandidate u κ (lowProjection hs (κ/512)) P) :
    ∃ F, Projection F ∧ 1 ≤ F.trace.re ∧
      RankGap u κ (lowProjection hs (κ/512)) F.rank ∧
      F.trace.re / 2 ≤ (lowProjection hs (κ/512) * F).trace.re ∧
      boundary u F ≤ 3 * α * F.trace.re := by
  obtain ⟨P,⟨hp,hn,hbp,he⟩,hmin⟩ := rank_minimum hex
  obtain ⟨F,hf,ht,hr,ho,hE⟩ := improved_candidate hs h hk hk' ha hsr hp hn hbp he
  refine ⟨F,hf,ht,?_,ho,hE⟩
  intro Q hq hq' hlf
  by_cases hz : Q=0
  · rw [hz,trace_zero,Complex.zero_re,mul_zero,zero_div]
    exact boundary_pos _ _
  by_contra! hh
  have hm := hmin Q ⟨hq,hz,hq',hh.le⟩
  omega

end LinearTest.Internal.Improvement

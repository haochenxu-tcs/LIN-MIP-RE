import Advance.LineCompress
import LinearTest.InternalUniform

/-! # Finite perturbation estimates when the enlargement is at most double -/
noncomputable section
namespace LinearTest.Path
open Matrix Finset Equiv Filter Atom Correction
open scoped Matrix Classical Topology
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 4096

variable {n A : Type} [Fintype n] [DecidableEq n] [Fintype A] [DecidableEq A]
  {r : A → ℕ}

theorem cut_ratio {x y : ℝ} (h : x^2 ≤ y^2) {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    (x / Real.sqrt (n:ℝ))^2 ≤ 2 * (y / Real.sqrt ((n+k:ℕ):ℝ))^2 := by
  have hh : ((n+k:ℕ):ℝ) ≤ 2 * (n:ℝ) := by exact_mod_cast (show n+k ≤ 2*n by omega)
  rw [div_pow,div_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),
    ← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul h hh (by positivity) (sq_nonneg _)).trans_eq (by ring)

theorem sign_perturb {G : Type} [Group G] {d : G → G → ℝ} (hd : BiInvariant d)
    (V R S T : G) {b : ℝ} (h : d (R*S*R⁻¹) T ≤ b) :
    d (V*S*V⁻¹) T ^2 ≤ 2*b^2+8*d R V^2 := by
  have h₁ := hd.mul (V*S) V⁻¹ (R*S) R⁻¹
  rw [hd.right,hd.inv,hd.symm V R] at h₁
  have h₂ := (hd.triangle (V*S*V⁻¹) (R*S*R⁻¹) T).trans (add_le_add h₁ h)
  linarith only [pow_le_pow_left₀ (hd.nonneg _ _) h₂ 2,sq_nonneg (2*d R V-b)]

theorem comm_perturb {G : Type} [Group G] {d : G → G → ℝ} (hd : BiInvariant d)
    (V R S : G) {b : ℝ} (h : d (R*S) (S*R) ≤ b) :
    d (V*S) (S*V) ^2 ≤ 2*b^2+8*d R V^2 := by
  have h₁ := hd.triangle (V*S) (R*S) (S*V)
  have h₂ := hd.triangle (R*S) (S*R) (S*V)
  rw [hd.right,hd.symm V R] at h₁
  rw [hd.left] at h₂
  have hh : d (V*S) (S*V) ≤ 2*d R V+b := by linarith only [h₁,h₂,h]
  linarith only [pow_le_pow_left₀ (hd.nonneg _ _) hh 2,sq_nonneg (2*d R V-b)]

variable [Nonempty n]

theorem trim_comm (e : n ≃ Pt r) (V : U r) {k : ℕ} (hk : k ≤ Fintype.card n)
    (Y K : unitaryGroup n ℂ) (R : U (extend r k)) {b : ℝ}
    (h : HS.dist₂ (R * lifted e V k K) (lifted e V k K * R) ≤ b) :
    HS.dist₂ (Y*K) (K*Y) ^2 ≤ 4*b^2 + 16*HS.dist₂ R (lifted e V k Y)^2 := by
  have hh := comm_perturb HS.invariant (lifted e V k Y) R _ h
  rw [← map_mul,← map_mul] at hh
  suffices HS.dist₂ (Y*K) (K*Y) ^2 ≤ 2*HS.dist₂ (lifted e V k (Y*K))
      (lifted e V k (K*Y)) ^2 by linarith only [this,hh]
  rw [← Frame.dist_map e V,HS.dist₂,HS.dist₂,card_extend,← Fintype.card_congr e]
  apply cut_ratio _ Fintype.card_pos hk
  simp only [lifted,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,pad_norm,le_refl]

theorem trim_sign {C : Subalgebra ℂ (Matrix n n ℂ)}
    (e : n ≃ Pt r) (V : U r) (hr : ∀ a, 0 < r a)
    (hz : ∀ B, B ∈ C.map (Frame.change e V) ↔ ∃ f, B = diagA r f)
    (s : unitaryGroup n ℂ) (hs : s.val ∈ C) (hh : s.val.IsHermitian)
    {k : ℕ} (hk : k ≤ Fintype.card n) (Y : unitaryGroup n ℂ)
    (R : U (extend r k)) {b : ℝ}
    (h : ∀ σ, ∃ τ, HS.dist₂ (R * signU (extend r k) σ * R⁻¹)
      (signU (extend r k) τ) ≤ b) :
    ∃ M ∈ C, Internal.delta (Y*s*Y⁻¹).val M ^2 ≤
      4*b^2 + 16*HS.dist₂ R (lifted e V k Y)^2 := by
  obtain ⟨σ,hσ⟩ := frame_sign e V hr hz s hs hh
  let σ' := fun o : Option A => o.elim true σ
  obtain ⟨τ,hτ⟩ := h σ'
  have hh' := sign_perturb HS.invariant (lifted e V k Y) R _ _ hτ
  obtain ⟨M,hm,hM⟩ := Subalgebra.mem_map.mp ((hz _).mpr
    ⟨signs (τ ∘ some),rfl⟩)
  refine ⟨M,hm,?_⟩
  suffices Internal.delta (Y*s*Y⁻¹).val M ^2 ≤ 2 * HS.dist₂
      (lifted e V k Y * signU (extend r k) σ' * (lifted e V k Y)⁻¹)
      (signU (extend r k) τ) ^2 by linarith only [this,hh']
  rw [Internal.delta,HS.dist₂,card_extend,← Fintype.card_congr e]
  apply cut_ratio _ Fintype.card_pos hk
  rw [← Frame.change_norm e V,map_sub,hM,Frame.change_unitary,map_mul,map_mul,map_inv,hσ]
  exact distance_cut (Frame.map e V Y) k σ' τ

end LinearTest.Path

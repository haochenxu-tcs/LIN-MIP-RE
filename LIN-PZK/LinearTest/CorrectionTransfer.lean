import LinearTest.CorrectionPoints
import LinearTest.PadEstimates

/-!
# Transport of relations and internal generators through correction

Negative pins are compared with the actual negative identity of the
enlarged space. The internal generator is rounded once, independently
of which external label is used in the commutation test.
-/

noncomputable section
namespace LinearTest.Correction
open Matrix Filter Atom Words
open scoped Matrix Topology

section Words
variable {A n I : Type} [Fintype A] [DecidableEq A] {r : A → ℕ}
    [Fintype n] [DecidableEq n]

theorem frame_neg_one (e : n ≃ Pt r) (V : U r) : Frame.map e V (-1) = -1 := by
  apply Subtype.ext
  rw [Frame.map_val]
  change V.val * reindex e e (-1 : Matrix n n ℂ) * V.valᴴ = -1
  rw [show reindex e e (-1 : Matrix n n ℂ) = -1 from
    show reindexAlgEquiv ℂ ℂ e (-1) = -1 by rw [map_neg, map_one],
    Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, show V.val * V.valᴴ = 1 from V.property.2]

theorem lifted_word (e : n ≃ Pt r) (V : U r) (k : ℕ)
    (Y : I → unitaryGroup n ℂ) (w : List (I × Bool)) :
    word (orient (fun i => lifted e V k (Y i))) w = lifted e V k (word (orient Y) w) := by
  unfold lifted
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, pad_word, Frame.move]

variable [Nonempty n]

/-- A signed relation incurs at most four times the added fraction of
dimension in squared normalized distance. No length factor is needed. -/
theorem lifted_signed (e : n ≃ Pt r) (V : U r) (k : ℕ)
    (Y : I → unitaryGroup n ℂ) (w : List (I × Bool)) (s : Bool) :
    HS.dist₂ (word (orient (fun i => lifted e V k (Y i))) w) (if s then -1 else 1) ^ 2 ≤
      HS.dist₂ (word (orient Y) w) (if s then -1 else 1) ^ 2 +
        4 * ((k : ℝ) / Fintype.card n) := by
  rw [lifted_word]
  let W := word (orient Y) w
  cases s
  · have ht := pow_le_pow_left₀ (HS.invariant.nonneg _ _) (lifted_dist e V k W 1) 2
    rw [map_one] at ht
    exact ht.trans (le_add_of_nonneg_right (by positivity))
  · have ht := pow_le_pow_left₀ (HS.invariant.nonneg _ _) (lifted_dist e V k W (-1)) 2
    have hi : lifted e V k (-1) = pad (includeOld r k) (includeOld_iso r k) (-1) := by
      unfold lifted
      rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, frame_neg_one]
    rw [hi] at ht
    change HS.dist₂ (pad (includeOld r k) (includeOld_iso r k) (Frame.map e V W)) (-1)^2 ≤ _
    rw [pad_neg_sq]
    refine add_le_add ht ?_
    rw [card_extend, ← Fintype.card_congr e, Nat.cast_add, add_sub_cancel_left, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (le_add_of_nonneg_right (by positivity))) (by norm_num)

end Words

section Limits
variable {A : ℕ → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    {r : ∀ i, A i → ℕ} [∀ i, Nonempty (Pt (r i))] {l : Filter ℕ}

theorem round_normalizer (K : ∀ i, U (r i))
    (hf : NormalizesSigns l K) (hb : NormalizesSigns l (fun i => (K i)⁻¹)) :
    ∃ (τ : ∀ i, Equiv.Perm (Pt (r i))) (u : ℕ → ℝ), Tendsto u l (𝓝 0) ∧
      ∀ i, Carries (K i) (τ i) (u i) ∧ Carries (K i)⁻¹ (τ i)⁻¹ (u i) := by
  obtain ⟨a, ha, _, fa⟩ := hf.uniform
  obtain ⟨b, hb', _, fb⟩ := hb.uniform
  let u := fun i => 4 * Real.sqrt (a i ^ 2 + b i ^ 2)
  choose τ hτ using fun i => Atom.round (fa i) (fb i)
  refine ⟨τ, u, ?_, ?_⟩
  · simpa only [zero_pow (by decide : 2 ≠ 0), zero_add, Real.sqrt_zero, mul_zero] using
      ((ha.pow 2).add (hb'.pow 2)).sqrt.const_mul 4
  intro i
  have ht := hτ i
  rw [← add_mul, Real.sqrt_mul (by positivity), ← mul_assoc] at ht
  exact ht

/-- Lift uniform asymptotic commutation of matrices to the particular
permutations already chosen for the external labels. -/
theorem point_commuting {F : ℕ → Type} (ρ : ∀ i, F i → U (r i))
    (T : ∀ i, F i → Equiv.Perm (Pt (r i))) {d : ℕ → ℝ} (hd : Tendsto d l (𝓝 0))
    (ht : ∀ i g, Carries (ρ i g) (T i g) (d i) ∧ Carries (ρ i g)⁻¹ (T i g)⁻¹ (d i))
    (K : ∀ i, U (r i)) (hf : NormalizesSigns l K)
    (hb : NormalizesSigns l (fun i => (K i)⁻¹))
    (hc : ∃ b : ℕ → ℝ, Tendsto b l (𝓝 0) ∧
      ∀ i g, HS.dist₂ (ρ i g * K i) (K i * ρ i g) ≤ b i) :
    ∃ (τ : ∀ i, Equiv.Perm (Pt (r i))) (u v : ℕ → ℝ),
      Tendsto u l (𝓝 0) ∧ Tendsto v l (𝓝 0) ∧
      (∀ i, Carries (K i) (τ i) (u i) ∧ Carries (K i)⁻¹ (τ i)⁻¹ (u i)) ∧
      ∀ i g, disagreement (T i g * τ i) (τ i * T i g) ≤ v i := by
  obtain ⟨τ, u, hu, hτ⟩ := round_normalizer K hf hb
  obtain ⟨b, hb', he⟩ := hc
  refine ⟨τ, u, fun i => 20 * (d i + u i)^2 + 4 * (b i)^2, hu, ?_, hτ, ?_⟩
  · simpa only [zero_add, zero_pow (by decide : 2 ≠ 0), mul_zero] using
      (((hd.add hu).pow 2).const_mul 20).add ((hb'.pow 2).const_mul 4)
  intro i g
  refine (commute_bound (ht i g).1 (ht i g).2 (hτ i).1 (hτ i).2).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (HS.invariant.nonneg _ _) (he i g) 2) (by norm_num))

end Limits
end LinearTest.Correction

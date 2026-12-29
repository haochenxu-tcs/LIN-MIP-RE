import LinearTest.InternalCriterion

/-! # The remaining uniform matrix approximation for internality

This equivalence isolates the rounding issue. It does not postulate the
existence of approximating algebras.
-/
noncomputable section
namespace LinearTest.Internal
open Matrix Filter Center
open scoped Matrix Topology
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace

variable {J : Type} [Fintype J] [Nonempty J]
    {X : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {U : Ultrafilter ℕ} {u : J → ∀ i, unitaryGroup (X i) ℂ}
    {C : ∀ i, Subalgebra ℂ (Matrix (X i) (X i) ℂ)} {P : Equations J}

def Rounds (U : Ultrafilter ℕ) (u : J → ∀ i, unitaryGroup (X i) ℂ) (b : ℕ → ℕ)
    (C : ∀ i, Subalgebra ℂ (Matrix (X i) (X i) ℂ)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in (U : Filter ℕ),
    ∀ A : Matrix (X i) (X i) ℂ, OpBound A 1 →
      delta (matrixExpectation (C i) A) ((lazyMatrix (fun j => u j i) ^ b i) A) ≤ ε

private theorem bound_scale {n : Type} [Fintype n] {A : Matrix n n ℂ} {R : ℝ}
    (ha : OpBound A R) : OpBound (((1+|R| : ℝ)⁻¹ : ℂ) • A) 1 := by
  intro Y
  rw [Matrix.smul_mul,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    one_mul,inv_mul_le_iff₀ (by positivity)]
  exact (ha Y).trans (mul_le_mul_of_nonneg_right
    ((le_abs_self R).trans (le_add_of_nonneg_left zero_le_one)) (norm_nonneg _))

theorem rounds_iff (hc : ∀ i, starClosed (C i)) (b : ℕ → ℕ) :
    Rounds U u b C ↔ ∀ A : Seq U X, (expectationSeq hc A : Space U X) =
      (powerSeq u b A : Space U X) := by
  constructor
  · intro h A
    obtain ⟨R,_,ha⟩ := A.property
    let t := 1 + |R|
    have ht : 0 < t := by unfold t; positivity
    apply (coe_eq_iff _ _).mpr
    refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun _ =>
      ha.trans_le (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)),fun ε hε => ?_⟩
    filter_upwards [h ((ε/2)/t) (by positivity)] with i hi
    have hs := hi _ (bound_scale (ha i))
    rw [delta,map_smul,map_smul,← smul_sub,norm_smul,norm_inv,Complex.norm_real,
      Real.norm_of_nonneg (by positivity),mul_div_assoc] at hs
    change t⁻¹ * _ ≤ _ at hs
    rw [inv_mul_le_iff₀ ht,mul_div_cancel₀ _ ht.ne'] at hs
    exact hs.trans_lt (half_lt_self hε)
  · intro h ε hε
    apply transfer zero_le_one
    intro A _
    exact ((coe_eq_iff _ _).mp (h A)).eventually_le_const hε

theorem Solves.rounding_iff (h : Solves (U : Filter ℕ) u P)
    (hu : (U : Filter ℕ) ≤ atTop) (hT : RelativeT.Property (Presented P) ⊤) :
    ∃ L : ℕ → ℕ, Tendsto L (U : Filter ℕ) atTop ∧
      ∀ b : ℕ → ℕ, Tendsto b (U : Filter ℕ) atTop → (∀ᶠ i in (U : Filter ℕ), b i ≤ L i) →
      ∀ C : ∀ i, Subalgebra ℂ (Matrix (X i) (X i) ℂ), (∀ i, starClosed (C i)) →
        (First (U : Filter ℕ) C u ↔ Rounds U u b C) := by
  obtain ⟨L,hL,hp⟩ := h.slow_powers hu hT
  refine ⟨L,hL,fun b hb hb' C hc => ?_⟩
  rw [first_iff_projection h hu hc,rounds_iff hc]
  simp only [hp b hb hb']

end LinearTest.Internal

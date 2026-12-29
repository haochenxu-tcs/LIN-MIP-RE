import LinearTest.TestBasis
import LinearTest.FilterMass

/-! # A common phase and common point model for the extracted strategy (P §2.3)

The conclusions explicitly quantify over the proposed atom bases. They
do not assert the existence of a basis with the required analytic errors.
The selector only chooses the raw relators to read on points. -/
noncomputable section
namespace LinearTest.Test
open Atom Words Finset Filter Parity
open scoped Classical BigOperators Topology Matrix
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable (p : ℕ) [Fact p.Prime] {I : ℕ → Type} [∀ i, Fintype (I i)] {t : ℕ → ℕ}
    (n L : ℕ) (v : ∀ i, Bits (t i) → Test (I i)) (y : ∀ i, I i)
    (hn : ∀ i z, Bounded n L (v i z))
    (B : ∀ i, Game.Strategy (game p n L (v i) (y i)))
    (hB : Tendsto (fun i => 1 - Game.score (B i)) atTop (𝓝 0))

include hn hB

theorem colors :
    ∃ R : ∀ i, ReflectSL.Native (I i) p,
      (∀ (A : ℕ → Type) [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
        (r : ∀ i, A i → ℕ) (E : ∀ i, (R i).n ≃ Pt (r i)) (V : ∀ i, U (r i))
        (l : Filter ℕ), l ≤ atTop →
        let Y := fun i => inBasis (R i) (E i) (V i)
        Tendsto (fun i => average (Y i) p (y i) (v i)) l (𝓝 0) ∧
        ∀ c : ∀ i, A i → ℂ,
          Tendsto (fun i => ‖(Y i (y i)).val - diagA (r i) (c i)‖ /
            Real.sqrt (N (r i))) l (𝓝 0) →
          ∃ f : ∀ i, A i → ZMod p,
            Tendsto (fun i => HS.dist₂ (Y i (y i)) (phase (liftColor (r i) (f i)))) l (𝓝 0) ∧
            ∀ b : ℝ, b < 1/36 → ∀ᶠ i in l, b < Atom.failure (liftColor (r i) (f i))) := by
  obtain ⟨R,hR,hp,hD⟩ := sequence p n L v y hn B hB
  refine ⟨R,?_⟩
  intro A ft de r E V l hl Y
  constructor
  · simpa only [Y,basis_average] using hR.mono_left hl
  intro c hc
  have hp' : Tendsto (fun i => HS.dist₂ (Y i (y i) ^ p) 1) l (𝓝 0) := by
    simpa only [Y,basis_period] using hp.mono_left hl
  obtain ⟨f,hf⟩ := phase_limit p (fun i => Y i (y i)) c hc hp'
  refine ⟨f,hf,fun b hb => ?_⟩
  let D i := original (R i) (E i) (V i) (phase (liftColor (r i) (f i)))
  have hD' : Tendsto (fun i => ReflectSL.phaseError (R i) (y i) (D i)) l (𝓝 0) := by
    simp only [D,basis_error]
    exact hf
  simpa only [D,basis_mass] using mass_filter hl hD D hD' b hb

theorem game_points :
    ∃ R : ∀ i, ReflectSL.Native (I i) p,
      ∀ (A : ℕ → Type) [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
        (r : ∀ i, A i → ℕ) (E : ∀ i, (R i).n ≃ Pt (r i)) (V : ∀ i, U (r i))
        (l : Filter ℕ), l ≤ atTop →
        let Y := fun i => inBasis (R i) (E i) (V i)
        ∀ c : ∀ i, A i → ℂ,
          Tendsto (fun i => ‖(Y i (y i)).val - diagA (r i) (c i)‖ /
            Real.sqrt (N (r i))) l (𝓝 0) →
          ∃ f : ∀ i, A i → ZMod p,
            Tendsto (fun i => HS.dist₂ (Y i (y i)) (phase (liftColor (r i) (f i)))) l (𝓝 0) ∧
            (∀ b : ℝ, b < 1/36 → ∀ᶠ i in l, b < Atom.failure (liftColor (r i) (f i))) ∧
            ∀ (u : ∀ i, W (I i) → Bool) (e : ℕ → ℝ), (∀ i, 0 ≤ e i) →
              Tendsto e l (𝓝 0) →
              (∀ i j, used (u i) (v i) j → NearSigns (Y i j) (e i^2 * N (r i))) →
              (∀ i j, used (u i) (v i) j → NearSigns (Y i j)⁻¹ (e i^2 * N (r i))) →
              ∃ S : ∀ i, I i → Equiv.Perm (Pt (r i)),
                (∀ i j, used (u i) (v i) j → Carries (Y i j) (S i j) (6*e i) ∧
                  Carries (Y i j)⁻¹ (S i j)⁻¹ (6*e i)) ∧
                Tendsto (fun i => 𝔼 z, pointLoss (u i) (S i) (f i) (v i z)) l (𝓝 0) := by
  obtain ⟨R,hR⟩ := colors p n L v y hn B hB
  refine ⟨R,?_⟩
  intro A ft de r E V l hl Y c hc
  letI : ∀ i, Nonempty (Pt (r i)) := fun i => nonempty (R i) (E i)
  obtain ⟨ha,hc'⟩ := hR A r E V l hl
  obtain ⟨f,hf,hm⟩ := hc' c hc
  refine ⟨f,hf,hm,?_⟩
  intro u e he ht hd hi
  choose S hS using fun i => rounded (u i) (v i) (he i) (hd i) (hi i)
  exact ⟨S,hS,point_limit u v hn ha hf (e := fun i => 6 * e i)
    (fun i => mul_nonneg (by norm_num) (he i)) (by simpa using ht.const_mul 6) S hS⟩

end LinearTest.Test

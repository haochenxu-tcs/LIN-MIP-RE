import LinearTest.InternalRounding
import LinearTest.SamplerPoints

/-! # From slow-power rounding to the sampler point model

The only coordinate realization input below is the vanishing unit-ball
error for a sequence of matrix expectations. The power cap is supplied
by the proof.
-/
noncomputable section
namespace LinearTest.Test
open Atom Filter Parity Finset
open scoped Topology BigOperators Classical Matrix

variable {I F : ℕ → Type} [∀ i, Fintype (I i)]
    [∀ i, Group (F i)] [∀ i, Fintype (F i)]
    {Γ : Type} [Group Γ] [Countable Γ] {G : Set Γ}
    {J D K : Type} [Fintype J] [Fintype D] {p : ℕ} [Fact p.Prime]
    {t : ℕ → ℕ} {n L : ℕ}

theorem sampler_points_rounding [Fintype K] (h : RelativeT.Property Γ ⊤) (hG : Subgroup.closure G = ⊤)
    (q : ∀ i, Γ →* F i) (hq : ∀ i, Function.Surjective (q i))
    (σ : ∀ i, I i → Option (F i)) (ext : ∀ i, F i → I i)
    (name : ∀ i j g, σ i j = some g → ext i g = j)
    (anchor : Γ → ∀ i, I i) (inner : D → ∀ i, I i)
    (g : K → ∀ i, I i) (j₀ : K) (E : Internal.Equations K)
    (u : ∀ i, W (I i) → Bool) (v : ∀ i, Bits (t i) → Test (I i))
    (hP : Presents v g E) (hT : RelativeT.Property (Internal.Presented E) ⊤)
    (hn : ∀ i z, Bounded n L (v i z)) (hsig : ∀ i, σ i (g j₀ i) = none)
    (hi : ∀ i j, used (u i) (v i) j → σ i j = none → ∃ a, inner a i = j)
    (hy : ∀ a, Commutes v (g j₀) (g a))
    (hf : ∀ a, Moves v g (inner a)) (hz : ∀ a ∈ G, Moves v g (anchor a))
    (C : ℝ) (ν : J → ∀ i, F i → ℝ)
    (hν : ∀ j i g, 0 ≤ ν j i g) (hs : ∀ j i, ∑ g, ν j i g = 1)
    (hdom : ∀ i s, occurrence (σ i) p (g j₀ i) (v i) s ≤ C * ∑ j, ν j i s)
    (hc : ∀ i, AnchorCoverage G (q i) (ext i) (fun a => anchor a i) (v i) C (fun j => ν j i))
    (B : ∀ i, Game.Strategy (game p n L (v i) (g j₀ i)))
    (hB : Tendsto (fun i => 1 - Game.score (B i)) atTop (𝓝 0)) :
    ∃ R : ∀ i, ReflectSL.Native (I i) p,
      Tendsto (fun i => ReflectSL.error (R i) (fun z => compile p (g j₀ i) (v i z)))
        atTop (𝓝 0) ∧
      letI : ∀ i, Fintype (R i).n := fun i => (R i).finite
      letI : ∀ i, DecidableEq (R i).n := fun i => (R i).decEq
      ∀ (U : Ultrafilter ℕ), (U : Filter ℕ) ≤ atTop →
      let l := (U : Filter ℕ)
      ∃ d : ℕ → ℕ, Tendsto d l atTop ∧
      ∀ b : ℕ → ℕ, Tendsto b l atTop → (∀ᶠ i in l, b i ≤ d i) →
      ∀ H : ∀ i, Subalgebra ℂ (Matrix (R i).n (R i).n ℂ),
        (∀ i M, M ∈ H i → Mᴴ ∈ H i) →
        Internal.Rounds U (fun j i => ReflectSL.unitary (R i) (g j i)) b H →
        ∃ (A : ℕ → Type) (_ : ∀ i, Fintype (A i)) (_ : ∀ i, DecidableEq (A i))
          (r : ∀ i, A i → ℕ) (f : ∀ i, A i → ZMod p)
          (P : ∀ i, I i → Equiv.Perm (Pt (r i))) (T : ∀ i, F i → Equiv.Perm (Pt (r i)))
          (d : ℕ → ℝ),
          (∀ i, 0 < N (r i)) ∧
          Tendsto (fun i => (N (r i) - Fintype.card (R i).n) / Fintype.card (R i).n) l (𝓝 0) ∧
          Tendsto d l (𝓝 0) ∧
          (∀ i a b, disagreement (T i a * T i b) (T i (a*b)) ≤ 45 * (d i)^2) ∧
          (∀ b : ℝ, b < 1/36 → ∀ᶠ i in l, b < Atom.failure (liftColor (r i) (f i))) ∧
          Tendsto (fun i => 𝔼 z, pointLoss (u i) (assignPerm (σ i) (P i) (T i))
            (f i) (v i z)) l (𝓝 0) ∧
          ∀ j : ∀ i, I i, (∀ i, used (u i) (v i) (j i) ∧ σ i (j i) = none) →
            (∀ a ∈ G, Commutes v (anchor a) j) →
            ∃ b : ℕ → ℝ, Tendsto b l (𝓝 0) ∧ ∀ i s,
              disagreement (T i s * P i (j i)) (P i (j i) * T i s) ≤ b i := by
  obtain ⟨R,he,hr⟩ := sampler_points h hG q hq σ ext name anchor inner g j₀ u v hn hsig hi hy hf hz C ν hν hs hdom hc B hB
  refine ⟨R,he,?_⟩
  letI : ∀ i, Fintype (R i).n := fun i => (R i).finite
  letI : ∀ i, DecidableEq (R i).n := fun i => (R i).decEq
  letI : Nonempty K := ⟨j₀⟩
  intro U hu
  have hsol := hP.solves R he hu
  obtain ⟨d,hd,hcap⟩ := hsol.rounding_iff hu hT
  refine ⟨d,hd,fun b hb hb' H hstar hm => ?_⟩
  have hfirst := (hcap b hb hb' H hstar).mpr hm
  exact hr _ hu H hstar (hfirst.represents hstar)

end LinearTest.Test

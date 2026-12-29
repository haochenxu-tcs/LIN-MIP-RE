import LinearTest.TestPresentation
import LinearTest.FrameCenter

/-! # The strategy-to-points implication with its precise commutant premise

All sampler hypotheses are about names, word lengths and distributions.
The external group still needs a proof of property (T). The remaining
analytic premise is the existence of representing subalgebras for the
extracted fixed tuple, expressed explicitly using Frame.Represents.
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

theorem sampler_points (h : RelativeT.Property Γ ⊤) (hG : Subgroup.closure G = ⊤)
    (q : ∀ i, Γ →* F i) (hq : ∀ i, Function.Surjective (q i))
    (σ : ∀ i, I i → Option (F i)) (ext : ∀ i, F i → I i)
    (name : ∀ i j g, σ i j = some g → ext i g = j)
    (anchor : Γ → ∀ i, I i) (inner : D → ∀ i, I i)
    (g : K → ∀ i, I i) (j₀ : K)
    (u : ∀ i, W (I i) → Bool) (v : ∀ i, Bits (t i) → Test (I i))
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
      ∀ (l : Filter ℕ), l ≤ atTop →
      ∀ H : ∀ i, Subalgebra ℂ (Matrix (R i).n (R i).n ℂ),
        (∀ i M, M ∈ H i → Mᴴ ∈ H i) →
        Frame.Represents l H (fun j i => ReflectSL.unitary (R i) (g j i)) →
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
  let y := g j₀
  obtain ⟨R,ha,hp,hD⟩ := sequence p n L v y hn B hB
  letI : ∀ i, Fintype (R i).n := fun i => (R i).finite
  letI : ∀ i, DecidableEq (R i).n := fun i => (R i).decEq
  refine ⟨R,ha,?_⟩
  intro l hl H hstar hrep
  obtain ⟨A,ft,de,r,E,V,_,hnorm,hphase⟩ := hrep.coordinates hstar
  letI : ∀ i, Nonempty (Pt (r i)) := fun i => nonempty (R i) (E i)
  let Y := fun i => inBasis (R i) (E i) (V i)
  have hY : Tendsto (fun i => average (Y i) p (y i) (v i)) l (𝓝 0) := by
    simpa only [Y,basis_average] using ha.mono_left hl
  obtain ⟨f,hcol⟩ := hphase j₀ p (fun j => central_limit v y R ha (hy j) hl) (hp.mono_left hl)
  let D' i := original (R i) (E i) (V i) (phase (liftColor (r i) (f i)))
  have hd : Tendsto (fun i => ReflectSL.phaseError (R i) (y i) (D' i)) l (𝓝 0) := by
    simp only [D',basis_error]
    exact hcol
  have hm (b : ℝ) (hb : b < 1/36) : ∀ᶠ i in l, b < Atom.failure (liftColor (r i) (f i)) := by
    simpa only [D',basis_mass] using mass_filter hl hD D' hd b hb
  have normal (a : ∀ i, I i) (hmv : Moves v g a) :
      NormalizesSigns l (fun i => Y i (a i)) ∧
      NormalizesSigns l (fun i => (Y i (a i))⁻¹) := by
    let U := fun i => ReflectSL.unitary (R i) (a i)
    have hf' : Frame.Conjugates l (fun j i => ReflectSL.unitary (R i) (g j i)) U :=
      moves_limit v y g R ha hmv hl true
    have hb' : Frame.Conjugates l (fun j i => ReflectSL.unitary (R i) (g j i))
        (fun i => (U i)⁻¹) := moves_limit v y g R ha hmv hl false
    refine ⟨hnorm U hf' hb',?_⟩
    have hn' := hnorm (fun i => (U i)⁻¹) hb' (by simpa only [inv_inv] using hf')
    simp only [map_inv] at hn'
    exact hn'
  obtain ⟨k,P,T,d,hk,hd',hmul,hm',ht,hcomm⟩ :=
    external_action h hG q hq σ ext name anchor inner Y y u v f hn hsig hi hY hcol hm
      (fun a => (normal _ (hf a)).1) (fun a => (normal _ (hf a)).2)
      (fun a h => (normal _ (hz a h)).1) (fun a h => (normal _ (hz a h)).2) C ν hν hs hdom hc
  letI : ∀ i, Nonempty (Pt (extend (r i) (k i))) :=
    fun i => Nonempty.map (old (r i) (k i)) inferInstance
  refine ⟨fun i => Option (A i),fun i => inferInstance,fun i => inferInstance,
    fun i => extend (r i) (k i),fun i a => a.elim 0 (f i),P,T,d,fun _ => n_pos _,
    ?_,hd',hmul,hm',ht,?_⟩
  · simpa only [N,card_extend,Fintype.card_congr (E _),Nat.cast_add,add_sub_cancel_left] using hk
  intro j hj hj'
  refine hcomm j hj (fun a h => ?_)
  have hc' := central_limit v y R ha (hj' a h) hl
  unfold Y inBasis
  simp only [← map_mul,Frame.dist_map]
  exact hc'

end LinearTest.Test

import LinearTest.DrawAddresses
import LinearTest.SamplerPoints

/-! # Parity strategy to points with the explicit G.1 sampler
The sampler below chooses the external block or the remaining sampler
with equal probability. The latter has to supply the structural words
and use only the five allowed arithmetic sites or internal names. The property (T) and representation
hypotheses of the analytic point-extraction theorem are retained. -/
noncomputable section
namespace LinearTest.Draw
open Atom Filter Parity Finset Test
open scoped Topology BigOperators Classical Matrix

attribute [local instance] gamma_countable

variable {I : ℕ → Type} [∀ i, Fintype (I i)]
    {D K : Type} [Fintype D] {p : ℕ} [Fact p.Prime]
    {m t : ℕ → ℕ} {n L : ℕ}

theorem anchored_points (ht : RelativeT.Property Gamma ⊤) (hm : ∀ i, 0 < m i)
    (name : ∀ i, Gamma → I i) (inner : D → ∀ i, I i)
    (g : K → ∀ i, I i) (j₀ : K)
    (u : ∀ i, W (Label (I i) (m i)) → Bool)
    (v : ∀ i, Bits (m i + (m i + t i)) → Test (Label (I i) (m i)))
    (hL : 3 ≤ L) (hn : ∀ i z, Bounded n L (v i z))
    (hi : ∀ i j, used (u i) (v i) (.inl j) → ∃ a, inner a i = j)
    (hy : ∀ a, Commutes v (fun i => .inl (g j₀ i)) (fun i => .inl (g a i)))
    (hf : ∀ a, Moves v (fun j i => .inl (g j i)) (fun i => .inl (inner a i)))
    (hz : ∀ a ∈ Set.range choose,
      Moves v (fun j i => .inl (g j i)) (fun i => .inl (name i a)))
    (E : ∀ i, Residue (m i)) (hc : ∀ i, UsesSites (E i) (v i))
    (B : ∀ i, Game.Strategy (game p n L (anchored (name i) (v i)) (.inl (g j₀ i))))
    (hB : Tendsto (fun i => 1 - Game.score (B i)) atTop (𝓝 0)) :
    ∃ R : ∀ i, ReflectSL.Native (Label (I i) (m i)) p,
      Tendsto (fun i => ReflectSL.error (R i)
        (fun z => compile p (.inl (g j₀ i)) (anchored (name i) (v i) z))) atTop (𝓝 0) ∧
      letI : ∀ i, Fintype (R i).n := fun i => (R i).finite
      letI : ∀ i, DecidableEq (R i).n := fun i => (R i).decEq
      ∀ (l : Filter ℕ), l ≤ atTop →
      ∀ H : ∀ i, Subalgebra ℂ (Matrix (R i).n (R i).n ℂ),
        (∀ i M, M ∈ H i → Mᴴ ∈ H i) →
        Frame.Represents l H (fun j i => ReflectSL.unitary (R i) (.inl (g j i))) →
        ∃ (A : ℕ → Type) (_ : ∀ i, Fintype (A i)) (_ : ∀ i, DecidableEq (A i))
          (r : ∀ i, A i → ℕ) (f : ∀ i, A i → ZMod p)
          (P : ∀ i, I i → Equiv.Perm (Pt (r i)))
          (T : ∀ i, GroupAt (m i) → Equiv.Perm (Pt (r i))) (d : ℕ → ℝ),
          (∀ i, 0 < N (r i)) ∧
          Tendsto (fun i => (N (r i) - Fintype.card (R i).n) / Fintype.card (R i).n) l (𝓝 0) ∧
          Tendsto d l (𝓝 0) ∧
          (∀ i a b, disagreement (T i a * T i b) (T i (a*b)) ≤ 45 * (d i)^2) ∧
          (∀ i a b, disagreement (T i (offset a) * T i (offset b))
            (T i (offset (a+b))) ≤ 45 * (d i)^2) ∧
          (∀ b : ℝ, b < 1/36 → ∀ᶠ i in l, b < Atom.failure (liftColor (r i) (f i))) ∧
          Tendsto (fun i => 𝔼 z, pointLoss (u i) (Sum.elim (P i) (T i))
            (f i) (anchored (name i) (v i) z)) l (𝓝 0) ∧
          Tendsto (fun i => 𝔼 z, pointLoss (u i) (Sum.elim (P i) (T i))
            (f i) (v i z)) l (𝓝 0) ∧
          ∀ j : ∀ i, I i, (∀ i, used (u i) (v i) (.inl (j i))) →
            (∀ a ∈ Set.range choose,
              Commutes v (fun i => .inl (name i a)) (fun i => .inl (j i))) →
            ∃ b : ℕ → ℝ, Tendsto b l (𝓝 0) ∧ ∀ i s,
              disagreement (T i s * P i (j i)) (P i (j i) * T i s) ≤ b i := by
  let C : ℝ := bound p n L * (5 : ℝ)
  have hC : 0 ≤ C := by unfold C; positivity
  have hdom (i) := site_occurrence (E i) (v i) (hn i) (hc i) p (g j₀ i)
  let W i := anchored (name i) (v i)
  let U i := externalTests (name i) (m i)
  let inner' : D ⊕ ↥(Set.range choose) → ∀ i, Label (I i) (m i) :=
    Sum.elim (fun a i => .inl (inner a i)) (fun a i => .inl (name i a.val))
  let G (j : K) (i : ℕ) : Label (I i) (m i) := .inl (g j i)
  have hi' (i) (j : Label (I i) (m i)) (hu : used (u i) (W i) j) (hp : parse j = none) :
      ∃ a, inner' a i = j := by
    cases j with
    | inr s => simp [parse] at hp
    | inl j =>
      rcases anchored_used (name i) (u i) (v i) j hu with ⟨a,ha,he⟩|hv
      · exact ⟨.inr ⟨a,ha⟩,congrArg Sum.inl he⟩
      · obtain ⟨a,he⟩ := hi i j hv
        exact ⟨.inl a,congrArg Sum.inl he⟩
  have hf' (a) : Moves W G (inner' a) := by
    cases a with
    | inl a => exact moves_mix U (hf a)
    | inr a => exact moves_mix U (hz a.val a.property)
  obtain ⟨R,he,hr⟩ := sampler_points (n := n) (L := L) ht choose_generates
    (fun i => reduction (m i)) (fun i => reduction_surjective (hm i))
    (fun _ => parse) (fun _ => Sum.inr) (fun i j s => (parse_unique j s).mp)
    (fun a i => Sum.inl (name i a)) inner' G j₀ u W
    (fun i => adjoin_bounded _ _ _ hL (hn i)) (fun _ => rfl) hi'
    (fun a => commutes_mix U (hy a)) hf' (fun a ha => moves_mix U (hz a ha))
    (512+C) (fun j i => laws (m i) j)
    (fun _ _ _ => firstLaw_nn _ _ _ _ _ _) (fun _ _ => firstLaw_total _ _ _ _ _)
    (fun i => adjoin_occurrence _ _ _ (hm i) parse (fun _ => rfl) (fun _ _ => rfl)
      p _ C hC (hdom i))
    (fun i => adjoin_coverage _ _ _ (hm i) C hC) B hB
  refine ⟨R,he,?_⟩
  letI : ∀ i, Fintype (R i).n := fun i => (R i).finite
  letI : ∀ i, DecidableEq (R i).n := fun i => (R i).decEq
  intro l hl H hstar hrep
  obtain ⟨A,ft,de,r,f,Q,T,d,hN,hdim,hd,hmul,hcolor,hmean,hcomm⟩ :=
    hr l hl H hstar hrep
  let P (i) (a : I i) := Q i (.inl a)
  have eq (i) : assignPerm parse (Q i) (T i) = Sum.elim (P i) (T i) := by
    funext j
    cases j <;> rfl
  simp only [eq] at hmean
  refine ⟨A,ft,de,r,f,P,T,d,hN,hdim,hd,hmul,?_,hcolor,hmean,?_,?_⟩
  · intro i a b
    rw [← offset_mul]
    exact hmul i _ _
  · refine squeeze_zero (fun i => expect_nonneg (fun z _ => pointLoss_nn _ _ _ _))
      (fun i => mix_right_le (U i) (v i) _ (pointLoss_nn _ _ _)) ?_
    simpa only [mul_zero] using hmean.const_mul 2
  · intro j hj hjc
    apply hcomm (fun i => .inl (j i))
    · intro i
      exact ⟨(mix_used (U i) (v i) _ _).mpr (Or.inr (hj i)),rfl⟩
    · exact fun a ha => commutes_mix U (hjc a ha)

end LinearTest.Draw

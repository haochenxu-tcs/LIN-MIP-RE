import LinearTest.CorrectionFrame
import LinearTest.AtomExtendSigns

/-!
# From approximate external labels to point permutations (P §2.3 and G.3)

The input labels act on the original matrix spaces, each with a prescribed
atom decomposition. Generator anchors may differ from the corresponding
labels by vanishing normalized error. Their normalization tests are made
before the change of dimension. The output controls all tested laws at
once, but uniform multiplication and sign rounding concern the corrected
representation, as required by G.2.
-/

noncomputable section
namespace LinearTest.Correction
open Matrix Filter Atom
open scoped Topology

section Finite
variable {A n : Type} [Fintype A] [DecidableEq A] {r : A → ℕ}
    [Fintype n] [DecidableEq n] [Nonempty n]

theorem lifted_dist (e : n ≃ Pt r) (V : U r) (k : ℕ)
    (Y Z : unitaryGroup n ℂ) :
    HS.dist₂ (lifted e V k Y) (lifted e V k Z) ≤ HS.dist₂ Y Z := by
  letI : Nonempty (Pt r) := Nonempty.map e inferInstance
  exact (expandU_dist₂_le r k (Frame.map e V Y) (Frame.map e V Z)).trans
    (Frame.dist_map e V Y Z).le

end Finite

section Sequences
variable {A n F : ℕ → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    {r : ∀ i, A i → ℕ} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    [∀ i, Nonempty (n i)] [∀ i, Group (F i)] [∀ i, Fintype (F i)] {l : Filter ℕ}
    {Γ : Type} [Group Γ] [Countable Γ] {S : Set Γ}

theorem normalizes_lifted (e : ∀ i, n i ≃ Pt (r i)) (V : ∀ i, U (r i))
    (k : ℕ → ℕ) (Y : ∀ i, unitaryGroup (n i) ℂ)
    (hy : NormalizesSigns l (fun i => Frame.map (e i) (V i) (Y i))) :
    NormalizesSigns l (fun i => lifted (e i) (V i) (k i) (Y i)) := by
  letI : ∀ i, Nonempty (Pt (r i)) := fun i => Nonempty.map (e i) inferInstance
  exact hy.expandU k

/-- Correction and rounding in one direction from raw matrix estimates.
The same permutations serve every pair of labels. Every fixed internal
sequence tested on the anchors commutes uniformly with the corrected
representation, with an error allowed to depend on that sequence. -/
theorem corrected_points (h : RelativeT.Property Γ ⊤) (hS : Subgroup.closure S = ⊤)
    (q : ∀ i, Γ →* F i) (hq : ∀ i, Function.Surjective (q i))
    (X : ∀ i, F i → unitaryGroup (n i) ℂ)
    (e : ∀ i, n i ≃ Pt (r i)) (V : ∀ i, U (r i))
    (Y : Γ → ∀ i, unitaryGroup (n i) ℂ)
    (hx : Tendsto (fun i => eta (X i)) l (𝓝 0))
    (ha : ∀ a ∈ S, Tendsto (fun i => etaAt (X i) (q i a)) l (𝓝 0))
    (hy : ∀ a ∈ S, Tendsto (fun i => HS.dist₂ (Y a i) (X i (q i a))) l (𝓝 0))
    (hf : ∀ a ∈ S, NormalizesSigns l (fun i => Frame.map (e i) (V i) (Y a i)))
    (hb : ∀ a ∈ S, NormalizesSigns l (fun i => (Frame.map (e i) (V i) (Y a i))⁻¹)) :
    ∃ (k : ℕ → ℕ) (ρ : ∀ i, F i →* U (extend (r i) (k i)))
      (T : ∀ i, F i → Equiv.Perm (Pt (extend (r i) (k i)))) (d : ℕ → ℝ),
      Tendsto (fun i => (k i : ℝ) / Fintype.card (n i)) l (𝓝 0) ∧
      (∀ ν : ∀ i, F i → ℝ, (∀ i h, 0 ≤ ν i h) → (∀ i, ∑ h, ν i h = 1) →
        Tendsto (fun i => etaLaw (X i) (ν i)) l (𝓝 0) →
        Tendsto (fun i => lawError (ρ i) (fun g => lifted (e i) (V i) (k i) (X i g)) (ν i))
          l (𝓝 0)) ∧
      (∀ a ∈ S, Tendsto (fun i =>
        HS.dist₂ (lifted (e i) (V i) (k i) (Y a i)) (ρ i (q i a))) l (𝓝 0)) ∧
      Tendsto d l (𝓝 0) ∧
      (∀ i g, Carries (ρ i g) (T i g) (d i) ∧ Carries (ρ i g)⁻¹ (T i g)⁻¹ (d i)) ∧
      (∀ i g u, disagreement (T i g * T i u) (T i (g*u)) ≤ 45 * (d i)^2) ∧
      (∃ b : ℕ → ℝ, Tendsto b l (𝓝 0) ∧
        ∀ i (g : F i) (s : Option (A i) → Bool), ∃ t : Option (A i) → Bool,
          HS.dist₂ (ρ i g * signU (extend (r i) (k i)) s * (ρ i g)⁻¹)
            (signU (extend (r i) (k i)) t) ≤ b i) ∧
      (∀ K : ∀ i, unitaryGroup (n i) ℂ,
        (∀ a ∈ S, Tendsto (fun i => HS.dist₂ (Y a i * K i) (K i * Y a i)) l (𝓝 0)) →
        ∃ b : ℕ → ℝ, Tendsto b l (𝓝 0) ∧ ∀ i (g : F i),
          HS.dist₂ (ρ i g * lifted (e i) (V i) (k i) (K i))
            (lifted (e i) (V i) (k i) (K i) * ρ i g) ≤ b i) := by
  obtain ⟨k, ρ, hk, hl⟩ := framed_sequence X e V hx
  let L (i : ℕ) := lifted (e i) (V i) (k i)
  let Y' (a : Γ) (i : ℕ) := L i (Y a i)
  letI : ∀ i, Nonempty (Pt (extend (r i) (k i))) :=
    fun i => Nonempty.map (fun x => old (r i) (k i) (e i x)) inferInstance
  have hd (a : Γ) (hs : a ∈ S) :
      Tendsto (fun i => HS.dist₂ (Y' a i) (ρ i (q i a))) l (𝓝 0) := by
    have ht := tested_anchor X (fun i => ρ i) (fun i g => L i (X i g)) hl
      (fun i => q i a) (ha a hs)
    have hw := (hy a hs).add ht
    rw [zero_add] at hw
    refine squeeze_zero (fun i => HS.invariant.nonneg _ _) (fun i => ?_) hw
    refine (HS.invariant.triangle _ (L i (X i (q i a))) _).trans ?_
    rw [HS.invariant.symm (L i (X i (q i a))) (ρ i (q i a))]
    exact add_le_add (lifted_dist _ _ _ _ _) le_rfl
  have hf' (a : Γ) (hs : a ∈ S) : NormalizesSigns l (Y' a) :=
    normalizes_lifted e V k (Y a) (hf a hs)
  have hb' (a : Γ) (hs : a ∈ S) : NormalizesSigns l (fun i => (Y' a i)⁻¹) := by
    have ht := normalizes_lifted (l := l) e V k (fun i => (Y a i)⁻¹)
      (by simpa only [map_inv] using hb a hs)
    simpa only [map_inv] using ht
  obtain ⟨T, d, hd', ht, hm⟩ := g2_action_of_normalizers h hS q hq ρ Y' hd hf' hb'
  refine ⟨k, ρ, T, d, hk, hl, hd, hd', ht, hm,
    g2_signs_of_normalizers h hS q hq ρ Y' hd hf' hb', ?_⟩
  intro K hK
  refine g2_commuting h hS q hq ρ Y' (fun i => L i (K i)) hd ?_
  intro a hs
  refine squeeze_zero (fun i => HS.invariant.nonneg _ _) (fun i => ?_) (hK a hs)
  change HS.dist₂ (L i (Y a i) * L i (K i)) (L i (K i) * L i (Y a i)) ≤ _
  rw [← map_mul, ← map_mul]
  exact lifted_dist _ _ _ _ _

end Sequences
end LinearTest.Correction

import SparseOpReplace
import SparsePhase
import LinearTest.TestPower

/-!
# From sparse products to a common point model

The words in `v` are the tests retained for point extraction. Their external
letter occurrences are dominated by the anchor and address laws, with
no assumption that these occurrences are independent. The multiplication
tests themselves are charged separately via (133) and (134).
-/
noncomputable section
namespace PZK.SparseOp

open LinearTest LinearTest.Test LinearTest.Atom LinearTest.Words Finset Filter
  LinearTest.Parity LinearTest.Correction
open scoped BigOperators Topology

section Sequences
variable {I A F : ℕ → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    {r : ∀ i, A i → ℕ} [∀ i, Nonempty (Pt (r i))]
    [∀ i, Group (F i)] [∀ i, Fintype (F i)] {l : Filter ℕ}
    {Γ : Type} [Group Γ] [Countable Γ] {S : Set Γ} [Fintype S]
    {J : Type} [Fintype J] {p : ℕ} [Fact p.Prime] {t : ℕ → ℕ} {n L : ℕ}

/-- Sparse-test version of `LinearTest.Test.corrected_tests_full`. A single assignment for the tested words and all uniform commutation
conclusions. The uniform error may depend on the chosen internal letter
sequence, independently of the external group element. -/
theorem sparse_tests (h : RelativeT.Property Γ ⊤) (hS : Subgroup.closure S = ⊤)
    (q : ∀ i, Γ →* F i) (hq : ∀ i, Function.Surjective (q i))
    (σ : ∀ i, I i → Option (F i)) (Y : ∀ i, I i → U (r i)) (X : ∀ i, F i → U (r i))
    (Z : Γ → ∀ i, U (r i))
    (y : ∀ i, I i) (u : ∀ i, W (I i) → Bool) (v : ∀ i, Bits (t i) → Test (I i))
    (f : ∀ i, A i → ZMod p) (e : ℕ → ℝ)
    (hn : ∀ i z, Bounded n L (v i z)) (hsig : ∀ i, σ i (y i) = none)
    (ha : Tendsto (fun i => average (assign (σ i) (Y i) (X i)) p (y i) (v i)) l (𝓝 0))
    (hy : Tendsto (fun i => HS.dist₂ (Y i (y i)) (phase (liftColor (r i) (f i)))) l (𝓝 0))
    (hm : ∀ b : ℝ, b < 1/36 → ∀ᶠ i in l, b < Atom.failure (liftColor (r i) (f i)))
    (he : Tendsto e l (𝓝 0))
    (hf : ∀ i j, used (u i) (v i) j → σ i j = none → NearSigns (Y i j) (e i^2 * N (r i)))
    (hb : ∀ i j, used (u i) (v i) j → σ i j = none → NearSigns (Y i j)⁻¹ (e i^2 * N (r i)))
    (hat : ∀ a ∈ S, Tendsto (fun i => etaAt (X i) (q i a)) l (𝓝 0))
    (hz : ∀ a ∈ S, Tendsto (fun i => HS.dist₂ (Z a i) (X i (q i a))) l (𝓝 0))
    (hzf : ∀ a ∈ S, NormalizesSigns l (Z a))
    (hzb : ∀ a ∈ S, NormalizesSigns l (fun i => (Z a i)⁻¹))
    (C : ℝ) (m : ℕ → ℕ) (a k : J → ∀ i, Fin (m i) → F i)
    (hk : ∀ j i, Function.Injective (k j i))
    (hp : ∀ j i, Function.Injective (fun z => a j i z * k j i z))
    (hc : ∀ i, Fintype.card (F i) = 168 * m i)
    (hdom : ∀ i g, occurrence (σ i) p (y i) (v i) g ≤
      C * ((∑ s : S, pointLaw (q i s) g) + ∑ j, frequency (a j i) g))
    (hlaw : ∀ j, Tendsto (fun i => test (X i) (a j i) (k j i)) l (𝓝 0)) :
    ∃ (k : ℕ → ℕ) (R : ∀ i, I i → Equiv.Perm (Pt (extend (r i) (k i))))
      (T : ∀ i, F i → Equiv.Perm (Pt (extend (r i) (k i)))) (d : ℕ → ℝ),
      Tendsto (fun i => (k i : ℝ) / N (r i)) l (𝓝 0) ∧ Tendsto d l (𝓝 0) ∧
      (∀ i g a, disagreement (T i g * T i a) (T i (g*a)) ≤ 45 * (d i)^2) ∧
      (∀ b : ℝ, b < 1/36 → ∀ᶠ i in l,
        b < Atom.failure (liftColor (extend (r i) (k i)) (fun a => Option.elim a 0 (f i)))) ∧
      Tendsto (fun i => 𝔼 z, pointLoss (u i) (assignPerm (σ i) (R i) (T i))
        (fun a => Option.elim a 0 (f i)) (v i z)) l (𝓝 0) ∧
      Tendsto (fun i => ham (R i (y i))) l (𝓝 0) ∧
      (∀ a ∈ S, ∀ j : ∀ i, I i, (∀ i, used (u i) (v i) (j i) ∧ σ i (j i) = none) →
        (∀ i, Y i (j i) = Z a i) →
        Tendsto (fun i => disagreement (R i (j i)) (T i (q i a))) l (𝓝 0)) ∧
      ∀ j : ∀ i, I i, (∀ i, used (u i) (v i) (j i) ∧ σ i (j i) = none) →
        (∀ a ∈ S, Tendsto (fun i =>
          HS.dist₂ (Z a i * Y i (j i)) (Y i (j i) * Z a i)) l (𝓝 0)) →
        ∃ b : ℕ → ℝ, Tendsto b l (𝓝 0) ∧ ∀ i g,
          disagreement (T i g * R i (j i)) (R i (j i) * T i g) ≤ b i := by
  classical
  have hgen : Subgroup.closure (Set.range (fun a : S => (a : Γ))) = ⊤ := by
    rw [Subtype.range_coe,hS]
  obtain ⟨X',_,_,hx',hat',hlaw',hclose,hlist⟩ :=
    replace_sequence (fun a : S => (a : Γ)) hgen h q hq X (fun a => hat a a.property)
  let ν : (S ⊕ J) → ∀ i, F i → ℝ :=
    Sum.elim (fun s i => pointLaw (q i s)) (fun j i => frequency (a j i))
  have hν (j : S ⊕ J) (i) (g : F i) : 0 ≤ ν j i g := by
    cases j with
    | inl s => exact pointLaw_nonneg _ _
    | inr j => exact frequency_nn _ _
  have hs (j : S ⊕ J) (i) : ∑ g, ν j i g = 1 := by
    cases j with
    | inl s => exact pointLaw_sum _
    | inr j =>
      haveI : NeZero (m i) := ⟨by have := Fintype.card_pos (α := F i); have := hc i; omega⟩
      exact frequency_total (a j i)
  have hμ (i) (g : F i) : occurrence (σ i) p (y i) (v i) g ≤ C * ∑ j, ν j i g := by
    rw [Fintype.sum_sum_type]
    exact hdom i g
  have hd (j : S ⊕ J) : Tendsto (fun i => lawError (X' i) (X i) (ν j i)) l (𝓝 0) := by
    cases j with
    | inl s =>
      simp only [ν,Sum.elim_inl,lawError_pointLaw]
      have hc' := (hclose (fun _ => s)).pow 2
      simpa only [HS.invariant.symm (X _ _) (X' _ _),zero_pow (by decide : 2 ≠ 0)] using hc'
    | inr j =>
      simp only [ν,Sum.elim_inr,lawError,frequency_apply]
      exact hlist m (a j) (k j) (hk j) (hp j) hc (hlaw j)
  have ha' := replace_limit p hn ha (replacement_marginals (y := y) (v := v)
    σ Y X X' p C ν hμ hd)
  have hz' (s : Γ) (hs : s ∈ S) :
      Tendsto (fun i => HS.dist₂ (Z s i) (X' i (q i s))) l (𝓝 0) := by
    have bound := (hz s hs).add (hclose (fun _ => ⟨s,hs⟩))
    rw [zero_add] at bound
    exact squeeze_zero (fun _ => HS.invariant.nonneg _ _)
      (fun i => HS.invariant.triangle _ (X i (q i s)) _) bound
  exact corrected_with_phase h hS q hq σ Y X' Z y u v f e hn hsig ha' hy hm he hf hb hx'
    (fun s _ => hat' (fun i => q i s)) hz' hzf hzb C ν hν hs hμ
    (fun j => hlaw' (ν j) (hν j) (hs j))

end Sequences

end PZK.SparseOp

import SparseOpDeck
import LinearTest.SamplerPoints
import Advance.UnitSolved

/-!
# Recovering a joint point model along the sparse tests

The finite algebra representing the commutant is obtained from the
tested presentation, using the reference reconstruction theorem. Both
estimates use one common change of basis. Adapted from SamplerPoints.
-/
noncomputable section
namespace PZK.SparseOp.Deck
open LinearTest LinearTest.Test LinearTest.Atom Filter LinearTest.Parity Finset
  LinearTest.Internal LinearTest.Correction
open scoped Topology BigOperators Classical Matrix
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
set_option Elab.async false

variable {I F : ℕ → Type} [∀ i, DecidableEq (F i)]
    [∀ i, Group (F i)] [∀ i, Fintype (F i)]
    {Γ : Type} [Group Γ] [Countable Γ] {G : Set Γ} [Fintype G]
    {J D K : Type} [Fintype J] [Fintype D] [Fintype K] {p : ℕ} [Fact p.Prime]
    {t : ℕ → ℕ} {n L : ℕ}

theorem read_matrices (h : RelativeT.Property Γ ⊤) (hG : Subgroup.closure G = ⊤)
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
    (C : ℝ) (m : ℕ → ℕ) (a : J → ∀ i, Fin (2^m i) → F i)
    (hc : ∀ i, Fintype.card (F i) = 168 * 2^m i)
    (enum : ∀ i, List (F i)) (hall : ∀ i g, g ∈ enum i)
    (ι : ∀ i, Slot (F i) G J (m i) ↪ Bits (extra G J + m i))
    (hdom : ∀ i b, occurrence (σ i) p (g j₀ i) (v i) b ≤
      C * ((∑ s : G, pointLaw (q i s) b) + ∑ j, frequency (a j i) b))

    {B : Equations K} (hP : Presents v g B) (hT : RelativeT.Property (Presented B) ⊤)
    (R : ∀ i, ReflectSL.Native (I i) p)
    (ha : Tendsto (fun i => ReflectSL.error (R i)
      (fun z => compile p (g j₀ i) (v i z))) atTop (𝓝 0))
    (hp : Tendsto (fun i => ReflectSL.periodError (R i) (g j₀ i)) atTop (𝓝 0))
    (hD : ∀ D' : ∀ i, (R i).Mat,
      Tendsto (fun i => ReflectSL.phaseError (R i) (g j₀ i) (D' i)) atTop (𝓝 0) →
      ∀ b : ℝ, b < 1/36 → ∀ᶠ i in atTop, b < (R i).mass (D' i))
    (hdck : Tendsto (fun i => ReflectSL.error (R i)
      (fun z => compile p (g j₀ i)
        (tape (ι i) (entry (ext i) (fun s : G => q i s) (fun s : G => anchor s i)
          (fun j => a j i) (fun j => SparseMatch.factor (enum i) (a j i))) z))) atTop (𝓝 0))
    (U : Ultrafilter ℕ) (hl : (U : Filter ℕ) ≤ atTop) :
      letI : ∀ i, Fintype (R i).n := fun i => (R i).finite
      let l := (U : Filter ℕ)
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
          Tendsto (fun i => ham (P i (g j₀ i))) l (𝓝 0) ∧
          (∀ a ∈ G, (∀ i, used (u i) (v i) (anchor a i) ∧ σ i (anchor a i) = none) →
            Tendsto (fun i => disagreement (P i (anchor a i)) (T i (q i a))) l (𝓝 0)) ∧
          ∀ j : ∀ i, I i, (∀ i, used (u i) (v i) (j i) ∧ σ i (j i) = none) →
            (∀ a ∈ G, Commutes v (anchor a) j) →
            ∃ b : ℕ → ℝ, Tendsto b l (𝓝 0) ∧ ∀ i s,
              disagreement (T i s * P i (j i)) (P i (j i) * T i s) ≤ b i := by
  let y := g j₀

  letI : ∀ i, Fintype (R i).n := fun i => (R i).finite
  letI : ∀ i, DecidableEq (R i).n := fun i => (R i).decEq
  letI : ∀ i, Nonempty (R i).n := fun i => Fintype.card_pos_iff.mp (R i).positive
  letI : Nonempty K := ⟨j₀⟩
  let l := (U : Filter ℕ)
  have hsol := hP.solves R ha hl
  obtain ⟨H,hstar,hrep⟩ := hsol.frame_represents hl hT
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

  obtain ⟨e,he,hsign⟩ := finite_signs (fun a i => Y i (inner a i))
    (fun a => (normal _ (hf a)).1) (fun a => (normal _ (hf a)).2)
  have sn (i j) (hu : used (u i) (v i) j) (hσ : σ i j = none) :
      NearSigns (Y i j) (e i ^ 2 * N (r i)) ∧ NearSigns (Y i j)⁻¹ (e i ^ 2 * N (r i)) := by
    obtain ⟨a,rfl⟩ := hi i j hu hσ
    exact hsign a i
  have htape : Tendsto (fun i => average (Y i) p (y i)
      (tape (ι i) (entry (ext i) (fun s : G => q i s) (fun s : G => anchor s i)
        (fun j => a j i) (fun j => SparseMatch.factor (enum i) (a j i))))) l (𝓝 0) := by
    simpa only [Y,basis_average] using hdck.mono_left hl
  obtain ⟨k,P,T,d,hk,hd',hmul,hm',ht,hy',ha',hcomm⟩ :=
    extraction h hG q hq σ Y ext anchor name y u v f e hn hsig hY hcol hm he
      (fun i j hu hσ => (sn i j hu hσ).1) (fun i j hu hσ => (sn i j hu hσ).2)
      (fun a h => (normal _ (hz a h)).1) (fun a h => (normal _ (hz a h)).2)
      C m a hc enum hall ι hdom htape
  letI : ∀ i, Nonempty (Pt (extend (r i) (k i))) :=
    fun i => Nonempty.map (old (r i) (k i)) inferInstance
  refine ⟨fun i => Option (A i),fun i => inferInstance,fun i => inferInstance,
    fun i => extend (r i) (k i),fun i a => a.elim 0 (f i),P,T,d,fun _ => n_pos _,
    ?_,hd',hmul,hm',ht,hy',ha',?_⟩
  · simpa only [N,card_extend,Fintype.card_congr (E _),Nat.cast_add,add_sub_cancel_left] using hk
  intro j hj hj'
  refine hcomm j hj (fun a h => ?_)
  have hc' := central_limit v y R ha (hj' a h) hl
  unfold Y inBasis
  simp only [← map_mul,Frame.dist_map]
  exact hc'

end PZK.SparseOp.Deck

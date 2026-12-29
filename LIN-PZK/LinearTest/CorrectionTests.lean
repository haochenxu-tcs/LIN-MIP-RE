import LinearTest.CorrectionPoints
import LinearTest.TestMarginal
import LinearTest.TestPad

/-!
# A common point model for the sampled tests (P §2.3 and G.3)

The initial tuple already uses atom coordinates. Internal letters need
normalization estimates only when read on points. External labels are
first corrected, then rounded in the enlarged basis. All laws, words,
colors, and products use the same enlargement and point permutations.
-/

noncomputable section
namespace LinearTest.Test
open Atom Words Finset Filter Parity Correction
open scoped BigOperators Topology

section Finite
variable {I A F : Type} [Fintype A] [DecidableEq A] {r : A → ℕ}
    {p t k : ℕ} {e d : ℝ}

def assignPerm {X : Type} (σ : I → Option F) (R : I → Equiv.Perm X)
    (T : F → Equiv.Perm X) (i : I) : Equiv.Perm X := (σ i).elim (R i) T

private theorem frame_id (W : U r) : Frame.map (Equiv.refl (Pt r)) 1 W = W := by
  apply Subtype.ext
  rw [Frame.map_val]
  change (1 : Matrix _ _ ℂ) * W.val * (1 : Matrix _ _ ℂ).conjTranspose = W.val
  rw [Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one]

private theorem lifted_id (k : ℕ) (W : U r) :
    lifted (Equiv.refl (Pt r)) 1 k W = padOld r k W := by
  change padOld r k (Frame.map (Equiv.refl (Pt r)) 1 W) = _
  rw [frame_id]

private theorem pad_assign (k : ℕ) (σ : I → Option F) (Y : I → U r) (X : F → U r) :
    assign σ (fun j => padOld r k (Y j)) (fun g => padOld r k (X g)) =
      fun j => padOld r k (assign σ Y X j) := by
  funext j
  cases h : σ j <;> simp [assign,h]

private theorem pad_internal {V : U r} (k : ℕ) (h : NearSigns V (e^2 * N r)) :
    NearSigns (padOld r k V) (|e|^2 * N (extend r k)) := by
  intro s
  obtain ⟨g,hg⟩ := h.padOld k s
  refine ⟨g,hg.trans ?_⟩
  rw [sq_abs,N,N,card_extend]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_add_right _ _)) (sq_nonneg _)

private theorem round_internal {V : U r} (k : ℕ)
    (h : NearSigns V (e^2 * N r)) (hi : NearSigns V⁻¹ (e^2 * N r)) :
    ∃ τ : Equiv.Perm (Pt (extend r k)),
      Carries (padOld r k V) τ (6 * |e|) ∧ Carries (padOld r k V)⁻¹ τ⁻¹ (6 * |e|) := by
  have hf := pad_internal k h
  have hb := pad_internal k hi
  rw [map_inv] at hb
  have hn : 0 ≤ N (extend r k) := Nat.cast_nonneg _
  apply round_of_loss _ (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _))
    (Real.sqrt_nonneg _))
  rw [mul_pow,Real.sq_sqrt hn,mul_pow]
  linarith only [hf.loss hb,mul_nonneg (sq_nonneg |e|) hn]

theorem assign_points (σ : I → Option F) (Y : I → U r) (ρ : F → U (extend r k))
    (T : F → Equiv.Perm (Pt (extend r k))) (u : W I → Bool) (v : Bits t → Test I)
    (hf : ∀ j, used u v j → σ j = none → NearSigns (Y j) (e^2 * N r))
    (hb : ∀ j, used u v j → σ j = none → NearSigns (Y j)⁻¹ (e^2 * N r))
    (ht : ∀ g, Carries (ρ g) (T g) d ∧ Carries (ρ g)⁻¹ (T g)⁻¹ d) :
    ∃ R : I → Equiv.Perm (Pt (extend r k)), ∀ j, used u v j →
      let B := assign σ (fun j => padOld r k (Y j)) ρ j
      let P := assignPerm σ R T j
      Carries B P (6 * |e| + |d|) ∧ Carries B⁻¹ P⁻¹ (6 * |e| + |d|) := by
  classical
  have H (j : I) : ∃ τ : Equiv.Perm (Pt (extend r k)), used u v j → σ j = none →
      Carries (padOld r k (Y j)) τ (6 * |e|) ∧
      Carries (padOld r k (Y j))⁻¹ τ⁻¹ (6 * |e|) := by
    by_cases h : used u v j ∧ σ j = none
    · obtain ⟨τ,hτ⟩ := round_internal k (hf j h.1 h.2) (hb j h.1 h.2)
      exact ⟨τ,fun _ _ => hτ⟩
    · exact ⟨1,fun hu hs => False.elim (h ⟨hu,hs⟩)⟩
  choose R hR using H
  refine ⟨R,fun j hu => ?_⟩
  cases hs : σ j with
  | none =>
    simp only [assign,assignPerm,hs,Option.elim_none]
    have he : 6*|e| ≤ 6*|e| + |d| := le_add_of_nonneg_right (abs_nonneg _)
    exact ⟨(hR j hu hs).1.mono he,(hR j hu hs).2.mono he⟩
  | some g =>
    simp only [assign,assignPerm,hs,Option.elim_some]
    have hd : d ≤ 6*|e| + |d| := (le_abs_self d).trans (le_add_of_nonneg_left (by positivity))
    exact ⟨(ht g).1.mono hd,(ht g).2.mono hd⟩

end Finite

section Sequences
variable {I A F : ℕ → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    {r : ∀ i, A i → ℕ} [∀ i, Nonempty (Pt (r i))]
    [∀ i, Group (F i)] [∀ i, Fintype (F i)] {l : Filter ℕ}
    {Γ : Type} [Group Γ] [Countable Γ] {S : Set Γ}
    {J : Type} [Fintype J] {p : ℕ} [Fact p.Prime] {t : ℕ → ℕ} {n L : ℕ}

/-- A single assignment for the tested words and all uniform commutation
conclusions. The uniform error may depend on the chosen internal letter
sequence, independently of the external group element. -/
theorem corrected_tests_full (h : RelativeT.Property Γ ⊤) (hS : Subgroup.closure S = ⊤)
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
    (hx : Tendsto (fun i => eta (X i)) l (𝓝 0))
    (hat : ∀ a ∈ S, Tendsto (fun i => etaAt (X i) (q i a)) l (𝓝 0))
    (hz : ∀ a ∈ S, Tendsto (fun i => HS.dist₂ (Z a i) (X i (q i a))) l (𝓝 0))
    (hzf : ∀ a ∈ S, NormalizesSigns l (Z a))
    (hzb : ∀ a ∈ S, NormalizesSigns l (fun i => (Z a i)⁻¹))
    (C : ℝ) (ν : J → ∀ i, F i → ℝ)
    (hν : ∀ j i g, 0 ≤ ν j i g) (hs : ∀ j i, ∑ g, ν j i g = 1)
    (hdom : ∀ i g, occurrence (σ i) p (y i) (v i) g ≤ C * ∑ j, ν j i g)
    (hlaw : ∀ j, Tendsto (fun i => etaLaw (X i) (ν j i)) l (𝓝 0)) :
    ∃ (k : ℕ → ℕ) (R : ∀ i, I i → Equiv.Perm (Pt (extend (r i) (k i))))
      (T : ∀ i, F i → Equiv.Perm (Pt (extend (r i) (k i)))) (d : ℕ → ℝ),
      Tendsto (fun i => (k i : ℝ) / N (r i)) l (𝓝 0) ∧ Tendsto d l (𝓝 0) ∧
      (∀ i g a, disagreement (T i g * T i a) (T i (g*a)) ≤ 45 * (d i)^2) ∧
      (∀ b : ℝ, b < 1/36 → ∀ᶠ i in l,
        b < Atom.failure (liftColor (extend (r i) (k i)) (fun a => Option.elim a 0 (f i)))) ∧
      Tendsto (fun i => 𝔼 z, pointLoss (u i) (assignPerm (σ i) (R i) (T i))
        (fun a => Option.elim a 0 (f i)) (v i z)) l (𝓝 0) ∧
      ∀ j : ∀ i, I i, (∀ i, used (u i) (v i) (j i) ∧ σ i (j i) = none) →
        (∀ a ∈ S, Tendsto (fun i =>
          HS.dist₂ (Z a i * Y i (j i)) (Y i (j i) * Z a i)) l (𝓝 0)) →
        ∃ b : ℕ → ℝ, Tendsto b l (𝓝 0) ∧ ∀ i g,
          disagreement (T i g * R i (j i)) (R i (j i) * T i g) ≤ b i := by
  have hf' (a : Γ) (ha : a ∈ S) : NormalizesSigns l
      (fun i => Frame.map (Equiv.refl (Pt (r i))) 1 (Z a i)) := by
    simpa only [frame_id] using hzf a ha
  have hb' (a : Γ) (ha : a ∈ S) : NormalizesSigns l
      (fun i => (Frame.map (Equiv.refl (Pt (r i))) 1 (Z a i))⁻¹) := by
    simpa only [frame_id] using hzb a ha
  obtain ⟨k,ρ,T,d,hk,hl,_,hd,ht,hprod,_,hc⟩ := corrected_points h hS q hq X
    (fun i => Equiv.refl (Pt (r i))) (fun _ => 1) Z hx hat hz hf' hb'
  simp only [lifted_id] at hl hc
  let Y' (i : ℕ) (j : I i) := padOld (r i) (k i) (Y i j)
  let X' (i : ℕ) (g : F i) := padOld (r i) (k i) (X i g)
  let f' (i : ℕ) (a : Option (A i)) := Option.elim a 0 (f i)
  let B (i : ℕ) := assign (σ i) (Y' i) (ρ i)
  letI : ∀ i, Nonempty (Pt (extend (r i) (k i))) :=
    fun i => Nonempty.map (old (r i) (k i)) inferInstance
  have ha' : Tendsto (fun i => average (assign (σ i) (Y' i) (X' i)) p (y i) (v i)) l (𝓝 0) := by
    refine squeeze_zero (fun i => expect_nonneg fun z _ => sq_nonneg _) (fun i => ?_) ha
    unfold Y' X'
    rw [pad_assign]
    exact average_pad p (k i) _ _ _
  have ht' : Tendsto (fun i => average (B i) p (y i) (v i)) l (𝓝 0) :=
    replace_anchored (y := y) (v := v) σ Y' X' (fun i => ρ i) p X hl
      C ν hν hs hdom hlaw hn ha'
  have hy' : Tendsto (fun i => HS.dist₂ (B i (y i))
      (phase (liftColor (extend (r i) (k i)) (f' i)))) l (𝓝 0) := by
    refine squeeze_zero (fun i => HS.invariant.nonneg _ _) (fun i => ?_) hy
    have hw := Atom.pad_dist (k i) (Y i (y i)) (phase (liftColor (r i) (f i)))
    unfold liftColor at hw
    rw [pad_phase] at hw
    simp only [B,assign,hsig,Option.elim_none]
    exact hw
  choose R hR using fun i => assign_points (σ i) (Y i) (ρ i) (T i) (u i) (v i)
    (hf i) (hb i) (ht i)
  refine ⟨k,R,T,d,hk,hd,hprod,mass_pad_limit k f hk hm,?_⟩
  have hd' : Tendsto (fun i => 6 * |e i| + |d i|) l (𝓝 0) := by
    simpa only [abs_zero,mul_zero,add_zero] using (he.abs.const_mul 6).add hd.abs
  refine ⟨?_,?_⟩
  · exact point_limit (Y := B) (f := f') (y := y) u v hn ht' hy'
      (fun i => by positivity) hd' (fun i => assignPerm (σ i) (R i) (T i)) hR

  intro j hj ha'
  obtain ⟨b,hb',hc'⟩ := hc (fun i => Y i (j i)) ha'
  refine ⟨fun i => 20 * (d i + (6 * |e i| + |d i|))^2 + 4 * b i^2,?_,?_⟩
  · simpa only [zero_add,zero_pow (by decide : 2 ≠ 0),mul_zero] using
      (((hd.add hd').pow 2).const_mul 20).add ((hb'.pow 2).const_mul 4)
  intro i g
  have hw := hR i (j i) (hj i).1
  simp only [assign,assignPerm,(hj i).2,Option.elim_none] at hw
  exact (commute_bound (ht i g).1 (ht i g).2 hw.1 hw.2).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (HS.invariant.nonneg _ _) (hc' i g) 2) (by norm_num)))

theorem corrected_tests (h : RelativeT.Property Γ ⊤) (hS : Subgroup.closure S = ⊤)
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
    (hx : Tendsto (fun i => eta (X i)) l (𝓝 0))
    (hat : ∀ a ∈ S, Tendsto (fun i => etaAt (X i) (q i a)) l (𝓝 0))
    (hz : ∀ a ∈ S, Tendsto (fun i => HS.dist₂ (Z a i) (X i (q i a))) l (𝓝 0))
    (hzf : ∀ a ∈ S, NormalizesSigns l (Z a))
    (hzb : ∀ a ∈ S, NormalizesSigns l (fun i => (Z a i)⁻¹))
    (C : ℝ) (ν : J → ∀ i, F i → ℝ)
    (hν : ∀ j i g, 0 ≤ ν j i g) (hs : ∀ j i, ∑ g, ν j i g = 1)
    (hdom : ∀ i g, occurrence (σ i) p (y i) (v i) g ≤ C * ∑ j, ν j i g)
    (hlaw : ∀ j, Tendsto (fun i => etaLaw (X i) (ν j i)) l (𝓝 0)) :
    ∃ (k : ℕ → ℕ) (R : ∀ i, I i → Equiv.Perm (Pt (extend (r i) (k i))))
      (T : ∀ i, F i → Equiv.Perm (Pt (extend (r i) (k i)))) (d : ℕ → ℝ),
      Tendsto (fun i => (k i : ℝ) / N (r i)) l (𝓝 0) ∧ Tendsto d l (𝓝 0) ∧
      (∀ i g a, disagreement (T i g * T i a) (T i (g*a)) ≤ 45 * (d i)^2) ∧
      (∀ b : ℝ, b < 1/36 → ∀ᶠ i in l,
        b < Atom.failure (liftColor (extend (r i) (k i)) (fun a => Option.elim a 0 (f i)))) ∧
      Tendsto (fun i => 𝔼 z, pointLoss (u i) (assignPerm (σ i) (R i) (T i))
        (fun a => Option.elim a 0 (f i)) (v i z)) l (𝓝 0) := by
  obtain ⟨k,R,T,d,hk,hd,hprod,hmass,hpoint,_⟩ :=
    corrected_tests_full h hS q hq σ Y X Z y u v f e hn hsig ha hy hm he hf hb hx hat
      hz hzf hzb C ν hν hs hdom hlaw
  exact ⟨k,R,T,d,hk,hd,hprod,hmass,hpoint⟩

end Sequences

end LinearTest.Test

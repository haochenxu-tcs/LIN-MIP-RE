import LinearTest.CorrectionTests

/-!
# Retaining the permutation estimate for the phase letter

The lifting and correction argument follows LinearTest.CorrectionTests.
An unused label can be assigned the identity. On used labels we compare
the permutation chosen by rounding to the identity carried by the exact
diagonal phase. This is the same permutation used by the point tests.
-/

noncomputable section
namespace PZK.SparseOp
open LinearTest LinearTest.Test LinearTest.Atom LinearTest.Words Finset Filter
  LinearTest.Parity LinearTest.Correction
open scoped BigOperators Topology Classical

section Finite
attribute [local instance] Matrix.frobeniusNormedAddCommGroup
variable {I A F : Type} [Fintype A] [DecidableEq A] {r : A → ℕ}
    {p t k : ℕ} {e d : ℝ}

private theorem phase_carries [NeZero p] (f : Pt r → ZMod p) :
    Carries (phase f) 1 0 := by
  unfold Carries
  rw [zero_mul]
  refine ⟨le_rfl,(Transport.one r).miss,fun u hu => ⟨u,hu,?_,?_⟩⟩
  · rw [phase_val,diagA,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
    simp only [mul_comm (ZMod.stdAddChar _) _,sub_self,norm_zero]
    exact le_rfl
  · simp [push,diagA]

private theorem phase_ham [NeZero p] [Nonempty (Pt r)]
    (f : Pt r → ZMod p) {V : U r} {τ : Equiv.Perm (Pt r)}
    (h : Carries V τ e) :
    ham τ ≤ 5 * e ^ 2 + 4 * HS.dist₂ V (phase f) ^ 2 := by
  have inv : (phase f)⁻¹ = phase (-f) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← phase_add,add_neg_cancel,phase_zero]
  have hi : Carries (phase f)⁻¹ 1⁻¹ 0 := by rw [inv,inv_one]; exact phase_carries _
  have he := h.compare (τ := 1) hi
  simpa only [disagreement_ham,inv_one,one_mul,zero_add] using he

private theorem assign_default (σ : I → Option F) (Y : I → U r) (ρ : F → U (extend r k))
    (T : F → Equiv.Perm (Pt (extend r k))) (u : W I → Bool) (v : Bits t → Test I)
    (hf : ∀ j, used u v j → σ j = none → NearSigns (Y j) (e^2 * N r))
    (hb : ∀ j, used u v j → σ j = none → NearSigns (Y j)⁻¹ (e^2 * N r))
    (ht : ∀ g, Carries (ρ g) (T g) d ∧ Carries (ρ g)⁻¹ (T g)⁻¹ d) :
    ∃ R : I → Equiv.Perm (Pt (extend r k)),
      (∀ j, used u v j →
        let B := assign σ (fun j => padOld r k (Y j)) ρ j
        let P := assignPerm σ R T j
        Carries B P (6 * |e| + |d|) ∧ Carries B⁻¹ P⁻¹ (6 * |e| + |d|)) ∧
      ∀ j, ¬ used u v j → R j = 1 := by
  obtain ⟨R,hR⟩ := assign_points σ Y ρ T u v hf hb ht
  refine ⟨fun j => if used u v j then R j else 1,fun j hj => ?_,
    fun j hj => if_neg hj⟩
  simpa only [assignPerm,if_pos hj] using hR j hj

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
theorem corrected_with_phase (h : RelativeT.Property Γ ⊤) (hS : Subgroup.closure S = ⊤)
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
      Tendsto (fun i => ham (R i (y i))) l (𝓝 0) ∧
      (∀ a ∈ S, ∀ j : ∀ i, I i, (∀ i, used (u i) (v i) (j i) ∧ σ i (j i) = none) →
        (∀ i, Y i (j i) = Z a i) →
        Tendsto (fun i => disagreement (R i (j i)) (T i (q i a))) l (𝓝 0)) ∧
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
  obtain ⟨k,ρ,T,d,hk,hl,hanch,hd,ht,hprod,_,hc⟩ := corrected_points h hS q hq X
    (fun i => Equiv.refl (Pt (r i))) (fun _ => 1) Z hx hat hz hf' hb'
  simp only [lifted_id] at hl hc hanch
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
  choose R hR hR0 using fun i => assign_default (σ i) (Y i) (ρ i) (T i) (u i) (v i)
    (hf i) (hb i) (ht i)
  refine ⟨k,R,T,d,hk,hd,hprod,mass_pad_limit k f hk hm,?_⟩
  have hd' : Tendsto (fun i => 6 * |e i| + |d i|) l (𝓝 0) := by
    simpa only [abs_zero,mul_zero,add_zero] using (he.abs.const_mul 6).add hd.abs
  refine ⟨?_,?_,?_,?_⟩
  · exact point_limit (Y := B) (f := f') (y := y) u v hn ht' hy'
      (fun i => by positivity) hd' (fun i => assignPerm (σ i) (R i) (T i)) hR

  · have bound := ((hd'.pow 2).const_mul 5).add ((hy'.pow 2).const_mul 4)
    simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at bound
    refine squeeze_zero (fun _ => ham_nonneg _) (fun i => ?_) bound
    by_cases hu : used (u i) (v i) (y i)
    · have hr := (hR i (y i) hu).1
      simp only [assignPerm,hsig,Option.elim_none] at hr
      exact phase_ham _ hr
    · rw [hR0 i (y i) hu,show ham (r := extend (r i) (k i)) 1 = 0 by simp [ham,moved]]
      positivity
  · intro a ha j hj heq
    have bound := (((hd.add hd').pow 2).const_mul 5).add (((hanch a ha).pow 2).const_mul 4)
    simp only [zero_add,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at bound
    refine squeeze_zero (fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (fun i => ?_) bound
    have hr := (hR i (j i) (hj i).1).1
    simp only [assign,assignPerm,(hj i).2,Option.elim_none,heq i] at hr
    exact hr.compare (ht i (q i a)).2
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


end Sequences
end PZK.SparseOp

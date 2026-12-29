import SparseOp

/-!
# A same-dimension repair for sparse multiplication tests

The exact representation of Lemma 6.5 may require an enlargement.
For use with the original full-table interface, a second construction
gives a replacement on the *old* space whose multiplication defect is
uniformly small for **all** pairs. The old and new letters are close
at every generator and on average for each tested address list.
-/
noncomputable section
namespace PZK.SparseOp

open LinearTest LinearTest.Correction Finset Matrix Filter
open scoped Matrix BigOperators Topology
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {I : Type} [Fintype I]

def repairConstant (K : ℝ) (I : Type) [Fintype I] :=
  K * (2 + 2 * Fintype.card I * (384*K+4))

section Finite

variable {F n d : Type} [Group F] [Fintype F] [Fintype n] [DecidableEq n]
    [Fintype d] [DecidableEq d]

/-- Select an increment at a point where it is at least as good as the
average. Translation by any element is controlled by the same gap. -/
private theorem increments (U : F → unitaryGroup n ℂ) (S : I → F)
    {K : ℝ} (k0 : 0 ≤ K) (gap : Gap S K)
    (ρ : F →* unitaryGroup d ℂ) (T : Matrix d n ℂ) (hT : Tᴴ * T = 1)
    (he : ∀ i, ‖(ρ (S i)).val - (pad T hT (U (S i))).val‖^2 ≤
      (384*K+4)*(∑ i, defect U (S i))) :
    ∃ X : F → unitaryGroup n ℂ, X 1 = 1 ∧
      ∀ g, ‖(ρ g).val - (pad T hT (X g)).val‖^2 ≤
        repairConstant K I * (∑ i, defect U (S i)) := by
  let A := twist ρ (fun g => pad T hT (U g))
  let err := fun g t => ‖A (g*t) - A t‖^2
  choose t _ ht using fun g => exists_min_image univ (err g) univ_nonempty
  refine ⟨fun g => U (g * t g) * (U (t g))⁻¹, by simp, fun g => ?_⟩
  have hvar : (𝔼 u, err g u) ≤ repairConstant K I * (∑ i, defect U (S i)) := by
    refine (gap.translate A g).trans
      ((mul_le_mul_of_nonneg_left (translation_sum U S ρ T hT he) k0).trans_eq ?_)
    unfold repairConstant
    ring
  have hp : err g (t g) ≤ 𝔼 u, err g u := by
    simpa only [Fintype.expect_const] using expect_le_expect (s := univ) (ht g)
  have heq : (pad T hT (U (g * t g) * (U (t g))⁻¹)).val * (pad T hT (U (t g))).val =
      (pad T hT (U (g * t g))).val := by
    change (pad T hT _ * pad T hT _).val = _
    rw [← map_mul,inv_mul_cancel_right]
  rw [← HS.right (pad T hT (U (t g))) ((ρ g).val - _),Matrix.sub_mul,heq,norm_sub_rev]
  unfold err A at hp
  rw [norm_twist] at hp
  exact hp.trans hvar

omit [Fintype F] in
private theorem full_product (X : F → unitaryGroup n ℂ)
    (ρ : F →* unitaryGroup d ℂ) (T : Matrix d n ℂ) (hT : Tᴴ * T = 1)
    {B : ℝ} (hb : ∀ g, ‖(ρ g).val - (pad T hT (X g)).val‖^2 ≤ B) (g u : F) :
    ‖(X (g*u)).val - (X g).val * (X u).val‖^2 ≤ 9 * B := by
  let W := fun a => pad T hT (X a)
  have h : ‖(W (g*u)).val - (W g).val * (W u).val‖ ≤
      ‖(ρ (g*u)).val - (W (g*u)).val‖ +
      (‖(ρ g).val - (W g).val‖ + ‖(ρ u).val - (W u).val‖) := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (ρ (g*u)).val _).trans (add_le_add ?_ ?_)
    · rw [norm_sub_rev]
    · rw [map_mul]
      change ‖(ρ g).val * (ρ u).val - _‖ ≤ _
      refine (norm_sub_le_norm_sub_add_norm_sub _ ((W g).val * (ρ u).val) _).trans ?_
      rw [← Matrix.sub_mul,← Matrix.mul_sub,HS.right,HS.left]
  have hB := (sq_nonneg _).trans (hb g)
  have hs (a : F) : ‖(ρ a).val - (W a).val‖ ≤ Real.sqrt B :=
    (Real.le_sqrt (norm_nonneg _) hB).mpr (hb a)
  have hv := h.trans (add_le_add (hs _) (add_le_add (hs _) (hs _)))
  change ‖(W (g*u)).val - (pad T hT (X g) * pad T hT (X u)).val‖ ≤ _ at hv
  unfold W at hv
  rw [← map_mul,pad_norm] at hv
  change ‖_ - (X g * X u).val‖^2 ≤ _
  refine (pow_le_pow_left₀ (norm_nonneg _) hv 2).trans ?_
  linarith only [Real.sq_sqrt hB]

private theorem change_bound (X U : unitaryGroup n ℂ)
    (R : unitaryGroup d ℂ) (T : Matrix d n ℂ) (hT : Tᴴ * T = 1) :
    ‖X.val - U.val‖^2 ≤
      2 * ‖R.val - (pad T hT X).val‖^2 + 2 * ‖R.val - (pad T hT U).val‖^2 := by
  rw [← pad_norm T hT X U,norm_sub_rev R.val (pad T hT X).val]
  refine (pow_le_pow_left₀ (norm_nonneg _)
    (norm_sub_le_norm_sub_add_norm_sub _ R.val _) 2).trans ?_
  linarith only [sq_nonneg (‖(pad T hT X).val - R.val‖ - ‖R.val - (pad T hT U).val‖)]


/-- A pointwise multiplication bound and simultaneous changes on the
two sorts of tested marginals, entirely in the original dimension. -/
theorem replace_finite (U : F → unitaryGroup n ℂ) (S : I → F)
    {K : ℝ} (k0 : 0 ≤ K) (gap : Gap S K) :
    ∃ X : F → unitaryGroup n ℂ, X 1 = 1 ∧
      (∀ g u, HS.dist₂ (X (g*u)) (X g * X u)^2 ≤
        9 * repairConstant K I * (∑ i, etaAt U (S i))) ∧
      (∀ i, HS.dist₂ (X (S i)) (U (S i))^2 ≤
        (2 * repairConstant K I + 2 * (384*K+4)) * (∑ j, etaAt U (S j))) ∧
      ∀ (N : ℕ) (h k : Fin N → F), Function.Injective k →
        Function.Injective (fun i => h i * k i) → Fintype.card F = 168*N →
        (𝔼 i, HS.dist₂ (X (h i)) (U (h i))^2) ≤
          (2 * repairConstant K I + 2 * listConstant K I) * (∑ j, etaAt U (S j)) +
            4 * test U h k := by
  obtain ⟨d,fd,dd,ρ,T,hT,_,_,he⟩ := correct_generators U S k0 gap
  obtain ⟨X,h1,hX⟩ := increments U S k0 gap ρ T hT he
  refine ⟨X,h1,?_,?_,?_⟩
  · intro g u
    rw [hs_sq_div,sum_etaAt_eq,← mul_div_assoc,mul_assoc]
    exact div_le_div_of_nonneg_right (full_product X ρ T hT hX g u) (Nat.cast_nonneg _)
  · intro i
    rw [hs_sq_div,sum_etaAt_eq,← mul_div_assoc,add_mul,mul_assoc,mul_assoc 2 (384*K+4)]
    exact div_le_div_of_nonneg_right
      ((change_bound _ _ (ρ (S i)) T hT).trans (add_le_add
        (mul_le_mul_of_nonneg_left (hX _) (by norm_num))
        (mul_le_mul_of_nonneg_left (he _) (by norm_num)))) (Nat.cast_nonneg _)
  · intro N h k hk hp hc
    haveI hN : NeZero N := ⟨by have := Fintype.card_pos (α := F); omega⟩
    have H := list_bound U S k0 gap ρ T hT he h k hk hp hc
    have H' := expect_le_expect (s := univ) (fun i _ =>
      (change_bound (X (h i)) (U (h i)) (ρ (h i)) T hT).trans
        (add_le_add (mul_le_mul_of_nonneg_left (hX (h i)) (by norm_num)) le_rfl))
    rw [expect_add_distrib,Fintype.expect_const,← mul_expect] at H'
    simp only [hs_sq_div,sum_etaAt_eq,list_test_eq,div_eq_mul_inv,← expect_mul]
    simp only [← div_eq_mul_inv,← mul_div_assoc,← add_div]
    refine div_le_div_of_nonneg_right (H'.trans ?_) (Nat.cast_nonneg _)
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left H (by norm_num : (0:ℝ) ≤ 2))).trans_eq ?_
    unfold listConstant
    ring

end Finite

section Means

variable {F n : Type} [Group F] [Fintype F] [Fintype n] [DecidableEq n]

theorem etaAt_eq (X : F → unitaryGroup n ℂ) (g : F) :
    etaAt X g = 𝔼 t, HS.dist₂ (X (g*t)) (X g * X t)^2 := by
  simp only [etaAt,hs_sq_div,div_eq_mul_inv,← expect_mul]
  rfl

theorem eta_eq (X : F → unitaryGroup n ℂ) : eta X = 𝔼 g, etaAt X g := by
  simp only [etaAt,eta,div_eq_mul_inv,← expect_mul]

theorem etaLaw_eq (X : F → unitaryGroup n ℂ) (ν : F → ℝ) :
    etaLaw X ν = ∑ g, ν g * etaAt X g := by
  simp only [etaAt,etaLaw,sum_div,mul_div_assoc]

theorem mean_bounds (X : F → unitaryGroup n ℂ) {B : ℝ}
    (hb : ∀ g t, HS.dist₂ (X (g*t)) (X g * X t)^2 ≤ B) :
    (0 ≤ eta X ∧ eta X ≤ B) ∧ (∀ g, 0 ≤ etaAt X g ∧ etaAt X g ≤ B) ∧
    ∀ ν : F → ℝ, (∀ g, 0 ≤ ν g) → (∑ g, ν g) = 1 → 0 ≤ etaLaw X ν ∧ etaLaw X ν ≤ B := by
  have ha (g : F) : 0 ≤ etaAt X g ∧ etaAt X g ≤ B := by
    rw [etaAt_eq]
    refine ⟨expect_nonneg fun _ _ => sq_nonneg _,?_⟩
    simpa only [Fintype.expect_const] using expect_le_expect (s := univ) (fun t _ => hb g t)
  refine ⟨?_,ha,?_⟩
  · rw [eta_eq]
    refine ⟨expect_nonneg fun g _ => (ha g).1,?_⟩
    simpa only [Fintype.expect_const] using expect_le_expect (s := univ) (fun g _ => (ha g).2)
  · intro ν hν hs
    rw [etaLaw_eq]
    refine ⟨sum_nonneg fun g _ => mul_nonneg (hν g) (ha g).1,?_⟩
    simpa only [← sum_mul,hs,one_mul] using sum_le_sum (s := univ)
      (fun g _ => mul_le_mul_of_nonneg_left (ha g).2 (hν g))

end Means

section Sequence
variable {Γ : Type} [Group Γ] {F n : ℕ → Type} [∀ j, Group (F j)] [∀ j, Fintype (F j)]
  [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)] {l : Filter ℕ}

/-- The repaired letters meet the three full-table hypotheses of the
old correction and permutation-recovery argument. Only the estimate on
changes to queried letters uses (134). -/
theorem replace_sequence (S : I → Γ) (hg : Subgroup.closure (Set.range S) = ⊤)
    (ht : RelativeT.Property Γ ⊤)
    (q : ∀ j, Γ →* F j) (hq : ∀ j, Function.Surjective (q j))
    (U : ∀ j, F j → unitaryGroup (n j) ℂ)
    (ha : ∀ i, Tendsto (fun j => etaAt (U j) (q j (S i))) l (𝓝 0)) :
    ∃ X : ∀ j, F j → unitaryGroup (n j) ℂ,
      (∀ j, X j 1 = 1) ∧
      (∃ b : ℕ → ℝ, Tendsto b l (𝓝 0) ∧
        ∀ j g t, HS.dist₂ (X j (g*t)) (X j g * X j t)^2 ≤ b j) ∧
      Tendsto (fun j => eta (X j)) l (𝓝 0) ∧
      (∀ g : ∀ j, F j, Tendsto (fun j => etaAt (X j) (g j)) l (𝓝 0)) ∧
      (∀ ν : ∀ j, F j → ℝ, (∀ j g, 0 ≤ ν j g) → (∀ j, ∑ g, ν j g = 1) →
        Tendsto (fun j => etaLaw (X j) (ν j)) l (𝓝 0)) ∧
      (∀ a : ℕ → I, Tendsto (fun j =>
        HS.dist₂ (U j (q j (S (a j)))) (X j (q j (S (a j))))) l (𝓝 0)) ∧
      ∀ (N : ℕ → ℕ) (h k : ∀ j, Fin (N j) → F j), (∀ j, Function.Injective (k j)) →
        (∀ j, Function.Injective (fun i => h j i * k j i)) →
        (∀ j, Fintype.card (F j) = 168 * N j) →
        Tendsto (fun j => test (U j) (h j) (k j)) l (𝓝 0) →
        Tendsto (fun j => 𝔼 i, HS.dist₂ (X j (h j i)) (U j (h j i))^2) l (𝓝 0) := by
  obtain ⟨K,hK,gap⟩ := gap_of_property S hg ht
  choose X h1 hb he hm using fun j =>
    replace_finite (U j) (q j ∘ S) hK.le (gap.push (q j) (hq j))
  have H : Tendsto (fun j => ∑ i, etaAt (U j) (q j (S i))) l (𝓝 0) := by
    simpa only [sum_const_zero] using tendsto_finset_sum univ (fun i _ => ha i)
  let b := fun j => 9 * repairConstant K I * (∑ i, etaAt (U j) (q j (S i)))
  have H' : Tendsto b l (𝓝 0) := by
    simpa only [mul_zero] using H.const_mul (9 * repairConstant K I)
  have hmean (j) := mean_bounds (X j) (hb j)
  refine ⟨X,h1,⟨b,H',hb⟩,?_,?_,?_,?_,?_⟩
  · exact squeeze_zero (fun j => (hmean j).1.1) (fun j => (hmean j).1.2) H'
  · intro g
    exact squeeze_zero (fun j => ((hmean j).2.1 (g j)).1) (fun j => ((hmean j).2.1 (g j)).2) H'
  · intro ν hν hs
    exact squeeze_zero (fun j => ((hmean j).2.2 (ν j) (hν j) (hs j)).1)
      (fun j => ((hmean j).2.2 (ν j) (hν j) (hs j)).2) H'
  · intro a
    have H'' : Tendsto (fun j =>
        HS.dist₂ (U j (q j (S (a j)))) (X j (q j (S (a j)))) ^ 2) l (𝓝 0) := by
      refine squeeze_zero (fun _ => sq_nonneg _) (fun j => ?_) (show Tendsto
        (fun j => (2 * repairConstant K I + 2 * (384*K+4)) * (∑ i, etaAt (U j) (q j (S i))))
        l (𝓝 0) by simpa only [mul_zero] using H.const_mul (2 * repairConstant K I + 2 * (384*K+4)))
      rw [HS.invariant.symm]
      exact he j (a j)
    simpa only [Real.sqrt_sq (HS.invariant.nonneg _ _),Real.sqrt_zero] using H''.sqrt
  · intro N h k hk hp hc hw
    refine squeeze_zero (fun _ => expect_nonneg fun _ _ => sq_nonneg _)
      (fun j => hm j (N j) (h j) (k j) (hk j) (hp j) (hc j)) ?_
    simpa only [Function.comp_apply,mul_zero,zero_add] using
      (H.const_mul (2 * repairConstant K I + 2 * listConstant K I)).add (hw.const_mul 4)

end Sequence

end PZK.SparseOp

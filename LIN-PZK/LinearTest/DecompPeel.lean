import LinearTest.DecompCut

/-! # Peeling by the sum of both directed cuts

On a subset P with ambient small-set expansion h, remove any internal
two-sided cut with cost below (h/2) times the mass of the smaller side.
The removed side still expands in the original model, so the boundary of
the remaining core decreases by at least (h/2) times the mass removed.
This avoids an auxiliary first-crossing argument.
-/
noncomputable section
namespace LinearTest.Decomp
open ExpanderMass Finset Equiv
open scoped Classical symmDiff

variable {I X : Type} [Fintype I] [Fintype X]
    {σ : I → Perm X} {h : ℝ}

def Ambient (σ : I → Perm X) (h : ℝ) (P : Set X) :=
  ∀ A ⊆ P, 2 * density A ≤ density P → h * density A ≤ cut σ A

def Inner (σ : I → Perm X) (h : ℝ) (R : Set X) :=
  ∀ A ⊆ R, 2 * density A ≤ density R →
    h * density A ≤ across σ A (R \ A) + across σ (R \ A) A

theorem smaller {A B : Set X} (h : A ⊆ B) (hl : density A < density B) :
    (points A).card < (points B).card := by
  refine card_lt_card ⟨fun _ hx => mem_points.mpr (h (mem_points.mp hx)),?_⟩
  intro ha
  exact not_le_of_gt hl (mono fun _ hx => mem_points.mp (ha (mem_points.mpr hx)))

theorem Ambient.mono {R P : Set X} (hp : Ambient σ h P) (hr : R ⊆ P) :
    Ambient σ h R :=
  fun _ ha he => hp _ (ha.trans hr) (he.trans (Decomp.mono hr))

theorem peel {P : Set X} (hp : Ambient σ h P) (hn : P.Nonempty) :
    ∃ C ⊆ P, C.Nonempty ∧ Inner σ (h/2) C ∧
      cut σ C + h/2 * (density P - density C) ≤ cut σ P := by
  induction hk₀ : (points P).card using Nat.strong_induction_on generalizing P with
  | h k ih =>
    by_cases hi : Inner σ (h/2) P
    · exact ⟨P,Set.Subset.rfl,hn,hi,by simp⟩
    unfold Inner at hi
    push_neg at hi
    obtain ⟨A,ha,hsize,hbad⟩ := hi
    have hpos : 0 < density A := by
      by_contra! hz
      have he := le_antisymm hz (density_nonneg A)
      rw [he,mul_zero] at hbad
      have nn (s t : Set X) : 0 ≤ across σ s t :=
        sum_nonneg fun _ _ => density_nonneg _
      exact not_lt_of_ge (add_nonneg (nn _ _) (nn _ _)) hbad
    have hs := split ha
    have hn' : 0 < density (P \ A) := by linarith
    have hk : (points (P \ A)).card < k := by
      rw [← hk₀]
      exact smaller Set.diff_subset (by linarith)
    obtain ⟨C,hc,hnc,hi,hb⟩ := ih _ hk (hp.mono Set.diff_subset) (nonempty hn') rfl
    refine ⟨C,hc.trans Set.diff_subset,hnc,hi,?_⟩
    linarith only [hb,hbad,cut_diff σ ha,hp A ha hsize,
      congrArg (fun t => h*t) hs]

/-- The numerical consequence of local smoothing used in the decomposition.
All eligible subsets of the initial good set share one cut threshold h. -/
def Smoothing (σ : I → Perm X) (h α : ℝ) (G : Set X) :=
  ∀ A ⊆ G, cut σ A < h * density A →
    ∃ U : Set X, density (U ∆ A) < density A / 2 ∧ cut σ U ≤ α * density U

theorem smooth_piece {α : ℝ} (ha : 0 ≤ α) {G R : Set X}
    (hsm : Smoothing σ h α G) (hr : R ⊆ G) (hn : R.Nonempty) :
    ∃ P ⊆ R, P.Nonempty ∧ Ambient σ h P ∧
      cut σ P + cut σ (R \ P) ≤ cut σ R + 6*α*density P := by
  by_cases hb : ∃ A ⊆ R, cut σ A < h * density A
  · let bad := univ.filter fun A : Set X => A ⊆ R ∧ cut σ A < h * density A
    obtain ⟨A,hA,hmin⟩ := exists_min_image bad density (by
      obtain ⟨A,hsub,hl⟩ := hb
      exact ⟨A,mem_filter.mpr ⟨mem_univ _,hsub,hl⟩⟩)
    obtain ⟨har,hbad⟩ := (mem_filter.mp hA).2
    obtain ⟨U,hu,he⟩ := hsm A (har.trans hr) hbad
    have h₁ : density U ≤ density A + density (U ∆ A) := by
      apply density_union_bound
      intro x hx
      exact or_iff_not_imp_left.mpr (fun hn => Or.inl ⟨hx,hn⟩)
    have h₂ : density A ≤ density (R ∩ U) + density (U ∆ A) := by
      apply density_union_bound
      intro x hx
      exact or_iff_not_imp_left.mpr (fun hn => Or.inr ⟨hx,fun h => hn ⟨har hx,h⟩⟩)
    have hn' : 0 < density A := by linarith [density_nonneg (U ∆ A)]
    refine ⟨R ∩ U, Set.inter_subset_left, nonempty (by linarith), ?_, ?_⟩
    · intro B hb hsmall
      by_contra! hlt
      have hall : B ∈ bad :=
        mem_filter.mpr ⟨mem_univ _,hb.trans Set.inter_subset_left,hlt⟩
      linarith only [hmin B hall,hsmall,mono (Set.inter_subset_right (s := R) (t := U)),h₁,hu,hn']
    · have haux := mul_le_mul_of_nonneg_left
        (show density U ≤ 3 * density (R ∩ U) by linarith) ha
      linarith only [haux,he,smooth_budget σ R U]
  · push_neg at hb
    refine ⟨R,Set.Subset.rfl,hn,fun A hA _ => hb A hA,?_⟩
    have hz : cut σ (∅ : Set X) = 0 := by simp [cut,boundary,density,points]
    rw [Set.diff_self,hz,add_zero]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (density_nonneg _))

end LinearTest.Decomp

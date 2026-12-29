import LinearTest.StarRestriction

/-! # Removal of small components

A union of surviving components has original boundary at most the
erased mass. Testing its indicator in approximate H1 yields an explicit
bound on its size whenever the original mass is at most 3/(4q).
-/
noncomputable section
namespace LinearTest.Pruning.Corners
open Finset Repair Filter
open scoped BigOperators Classical Topology

section Finite
variable {F V E : Type} [Fintype F] (G : Corners F V E)
    {q l ε : ℝ} {B : Set V} {R : Set E}

def Closed (B : Set V) (R : Set E) (S : Set V) : Prop :=
  ∀ i, ¬G.lost B R i → G.base i ∈ S → G.head i ∈ S

def liveMass (B : Set V) (R : Set E) (S : Set V) :=
  𝔼 i, ind (G.base i ∈ S ∧ ¬G.lost B R i)

theorem live_bounds (B : Set V) (R : Set E) (S : Set V) :
    G.liveMass B R S ≤ G.Bmass S ∧ G.Bmass S ≤ G.liveMass B R S + G.loss B R := by
  refine ⟨expect_le_expect fun _ _ => ind_mono And.left,?_⟩
  rw [liveMass,loss,← expect_add_distrib]
  apply expect_le_expect
  intro i _
  exact le_trans (ind_mono fun h => by
    by_cases hi : G.lost B R i
    · exact Or.inr hi
    · exact Or.inl ⟨h,hi⟩) (ind_or _ _)

theorem closed_bound (hl : l ≤ 1/8) (hw : G.ApproxH1 q l ε)
    {S : Set V} (hs : G.Closed B R S) (hm : q * G.Bmass S ≤ 3/4) :
    G.liveMass B R S ≤ 8 * (ε + G.loss B R) := by
  let f := fun x => ind (x ∈ S)
  have h : G.liveMass B R S ≤ G.pair f f := by
    apply expect_le_expect
    intro i _
    by_cases hi : G.base i ∈ S ∧ ¬G.lost B R i
    · rw [show ind (G.base i ∈ S ∧ ¬G.lost B R i) = 1 from if_pos hi,
        show f (G.base i) = 1 from if_pos hi.1,show f (G.head i) = 1 from if_pos (hs i hi.2 hi.1)]
      norm_num
    rw [ind,if_neg hi]
    exact mul_nonneg (ind_mem _).1 (ind_mem _).1
  have hw' := hw f (fun _ => ⟨(ind_mem _).1,(ind_mem _).2.trans (by norm_num)⟩)
  have hf : G.second f = G.Bmass S := by simp only [second,f,ind_sq];rfl
  rw [hf,show G.mean f = G.Bmass S from rfl] at hw'
  obtain ⟨h₁,h₂⟩ := G.live_bounds B R S
  linarith only [h,hw',h₁,h₂,mul_le_mul_of_nonneg_right hm (G.Bmass_nn S),
    mul_le_mul_of_nonneg_right hl (G.Bmass_nn S)]

/-- The list consists of the successive unions of small components.
The increment bound uses surviving mass in the original units. -/
theorem small_union (hq : 0 < q) (hl : l ≤ 1/8) (hw : G.ApproxH1 q l ε)
    (S : ℕ → Set V) (k : ℕ) (hs : ∀ j, j ≤ k → G.Closed B R (S j))
    (h₀ : S 0 = ∅) (hi : ∀ j, j < k → G.liveMass B R (S (j+1)) ≤
      G.liveMass B R (S j) + 1/(2*q))
    (ht : q*(8*(ε+G.loss B R)+G.loss B R) ≤ 1/4) :
    G.liveMass B R (S k) ≤ 8*(ε+G.loss B R) := by
  induction k with
  | zero =>
    apply G.closed_bound hl hw (hs 0 le_rfl)
    norm_num [h₀,Bmass,ind]
  | succ k ih =>
    have hh := ih (fun j hj => hs j (by omega)) (fun j hj => hi j (by omega))
    apply G.closed_bound hl hw (hs (k+1) le_rfl)
    have hb := (G.live_bounds B R (S (k+1))).2
    have he : q * (1/(2*q)) = 1/2 := by field_simp;ring
    linarith only [ht,he,mul_le_mul_of_nonneg_left hb hq.le,
      mul_le_mul_of_nonneg_left (hi k (by omega)) hq.le,mul_le_mul_of_nonneg_left hh hq.le]

end Finite

variable {F V E : ℕ → Type} [∀ n, Fintype (F n)]
    (G : ∀ n, Corners (F n) (V n) (E n)) {q : ℕ} {γ : ℝ}

theorem discard_limit (hq : 0 < q) (hg : 0 < γ) (hg' : γ < 1/2)
    (hl : γ/(1-γ) ≤ 1/8)
    (hm : ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop →
      Nonempty (MomentModel G U q γ))
    (B : ∀ n, Set (V n)) (R : ∀ n, Set (E n))
    (hloss : Tendsto (fun n => (G n).loss (B n) (R n)) atTop (𝓝 0))
    (S : ∀ n, ℕ → Set (V n)) (K : ℕ → ℕ)
    (hs : ∀ n j, j ≤ K n → (G n).Closed (B n) (R n) (S n j))
    (h₀ : ∀ n, S n 0 = ∅)
    (hi : ∀ n j, j < K n → (G n).liveMass (B n) (R n) (S n (j+1)) ≤
      (G n).liveMass (B n) (R n) (S n j) + 1/(2*(q:ℝ))) :
    Tendsto (fun n => (G n).liveMass (B n) (R n) (S n (K n))) atTop (𝓝 0) := by
  obtain ⟨ε,_,he,hw⟩ := uniform_h1 G hq hg hg' hm
  have ht := (he.add hloss).const_mul 8
  simp only [add_zero,mul_zero] at ht
  have ht' := (ht.add hloss).const_mul (q:ℝ)
  simp only [add_zero,mul_zero] at ht'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall fun n => expect_nonneg fun _ _ => (ind_mem _).1
  filter_upwards [ht'.eventually (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num))] with n hn
  exact (G n).small_union (by exact_mod_cast hq) hl (hw n) (S n) (K n)
    (hs n) (h₀ n) (hi n) (le_of_lt hn)

end LinearTest.Pruning.Corners

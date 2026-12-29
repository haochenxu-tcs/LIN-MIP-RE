import LinearTest.RepairResult

/-!
# Uniform correction and distance for the union of retained components

Each component may have a different number of flags and vertices and
different local row dimensions. The uniform bound M is on unpunctured
star sizes. The measure μ of a component can be its original mass,
provided the retained components meet the indicated lower bound.
-/
noncomputable section
namespace LinearTest.Repair
open Finset Star Flags Flags.Chart Pruning Filter
open scoped BigOperators Classical Topology

structure Component (p M : ℕ) [Fact p.Prime] (δ η : ℝ) where
  F : Type
  V : Type
  E : Type
  T : Type
  F₀ : Type
  V₀ : Type
  E₀ : Type
  [finF : Fintype F]
  [finV : Fintype V]
  [finE : Fintype E]
  [finT : Fintype T]
  [finF₀ : Fintype F₀]
  [finE₀ : Fintype E₀]
  [nonemp : Nonempty F]
  U : V → Type
  [add : ∀ v, AddCommGroup (U v)]
  [modu : ∀ v, Module (ZMod p) (U v)]
  [finU : ∀ v, Fintype (U v)]
  G : Flags F V E T
  H : Corners F₀ V₀ E₀
  B : Set V₀
  R : Set E₀
  A : G.Inclusion H B R
  S : ∀ v, G.Site v p (U v)
  D : E → Frame p T
  stable : H.Stable δ η B R
  sizes : A.Sizes p U
  reverse : ∀ i, D (G.edge (G.swap i)) = D (G.edge i)
  fits : ∀ v, (S v).Fits D
  full : G.Full
  six : G.Six
  connected : G.Connected
  bound : ∀ v, Fintype.card (W (U v) p) ≤ M

namespace Component
attribute [instance] finF finV finE finT finF₀ finE₀ nonemp add modu finU
variable {m p M : ℕ} [Fact p.Prime] {δ η q : ℝ} (C : Component p M δ η)

abbrev Input := ∀ v, W (C.U v) p → ZMod p
def space := mixedCode C.S
def err (X : C.Input) := 2 * glueError C.S X + 8 * M * C.G.panelError X
def diff (X : C.Input) (g : C.T → ZMod p) := 𝔼 i, C.G.mismatch (corners C.S X) g i

theorem err_nn (X : C.Input) : 0 ≤ C.err X := by
  have h₁ : 0 ≤ glueError C.S X := expect_nonneg fun _ _ => (ind_mem _).1
  have h₂ : 0 ≤ C.G.panelError X := expect_nonneg fun _ _ => panelTest_nn _
  unfold err
  positivity

theorem diff_nn (X : C.Input) (g : C.T → ZMod p) : 0 ≤ C.diff X g :=
  expect_nonneg fun _ _ => (ind_mem _).1

theorem distance (hp : Sufficient m p δ η) (g : C.T → ZMod p) (hg : g ∈ C.space) (hn : g ≠ 0) :
    lower (1/Real.sqrt p) η ≤ 𝔼 t, ind (g t ≠ 0) := by
  have h := retained C.A C.S hp C.stable C.sizes C.reverse C.fits C.full C.six C.connected C.bound
  exact h.2.1 g hg hn

theorem correct (hp : Sufficient m p δ η) (X : C.Input) (he : C.err X < tol/512) :
    ∃ g ∈ C.space, C.diff X g ≤ (12+8*(M:ℝ)) * C.err X := by
  have h := retained C.A C.S hp C.stable C.sizes C.reverse C.fits C.full C.six C.connected C.bound
  obtain ⟨g,hg,hcost⟩ := h.2.2.2 X he
  have h₁ : 0 ≤ glueError C.S X := expect_nonneg fun _ _ => (ind_mem _).1
  have h₂ : 0 ≤ C.G.panelError X := expect_nonneg fun _ _ => panelTest_nn _
  refine ⟨g,hg,hcost.trans ?_⟩
  unfold err
  push_cast
  have hM := Nat.cast_nonneg (α:=ℝ) M
  linarith only [h₁,mul_nonneg hM h₁,mul_nonneg hM h₂,mul_nonneg (sq_nonneg (M:ℝ)) h₂]

section Family

variable {I : Type} [Fintype I] (A : I → Component p M δ η) (μ : I → ℝ)

def unionCode := productCode (fun i => (A i).space)
def test (X : ∀ i, (A i).Input) := ∑ i, μ i * (A i).err (X i)
def loss (X : ∀ i, (A i).Input) (f : ∀ i, (A i).T → ZMod p) :=
  ∑ i, μ i * (A i).diff (X i) (f i)

theorem loss_nn (hμ : ∀ i, 0 ≤ μ i) (X : ∀ i, (A i).Input) (f : ∀ i, (A i).T → ZMod p) :
    0 ≤ loss A μ X f :=
  sum_nonneg fun i _ => mul_nonneg (hμ i) ((A i).diff_nn _ _)

theorem weighted_distance (hp : Sufficient m p δ η) (hq : 0 < q)
    (hm : ∀ i, 1/(2*q) ≤ μ i) (f : ∀ i, (A i).T → ZMod p)
    (hf : f ∈ unionCode A) (hn : f ≠ 0) :
    lower (1/Real.sqrt p) η / (2*q) ≤ mass μ f := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have hμ (j) : 0 ≤ μ j := le_trans (by positivity) (hm j)
  have hl := (A i).distance hp _ (hf i) hi
  have hh := mul_le_mul (hm i) le_rfl
    (expect_nonneg (s:=univ) fun t _ => (ind_mem (f i t ≠ 0)).1) (hμ i)
  rw [one_div,inv_mul_eq_div] at hh
  refine (div_le_div_of_nonneg_right hl (by positivity)).trans (hh.trans ?_)
  exact single_le_sum (f:=fun j => μ j * 𝔼 t, ind (f j t ≠ 0))
    (fun j _ => mul_nonneg (hμ j) (expect_nonneg fun _ _ => (ind_mem _).1)) (mem_univ _)

theorem weighted_correction (hp : Sufficient m p δ η) (hq : 0 < q)
    (hm : ∀ i, 1/(2*q) ≤ μ i) (X : ∀ i, (A i).Input)
    (he : test A μ X < (tol/512)/(2*q)) :
    ∃ g ∈ unionCode A, loss A μ X g ≤ (12+8*(M:ℝ)) * test A μ X := by
  have hμ (j) : 0 ≤ μ j := le_trans (by positivity) (hm j)
  have hh (i) : (A i).err (X i) < tol/512 := by
    have h₁ : μ i * (A i).err (X i) ≤ test A μ X :=
      single_le_sum (f:=fun j => μ j * (A j).err (X j))
        (fun j _ => mul_nonneg (hμ j) ((A j).err_nn _)) (mem_univ i)
    have h₂ := (mul_le_mul_of_nonneg_right (hm i) ((A i).err_nn (X i))).trans_lt (h₁.trans_lt he)
    rw [one_div,inv_mul_eq_div] at h₂
    exact (div_lt_div_iff_of_pos_right (by positivity : 0 < 2*q)).mp h₂
  choose g hg hg' using fun i => (A i).correct hp (X i) (hh i)
  refine ⟨g,hg,?_⟩
  unfold loss test
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_left_comm (12+8*(M:ℝ))]
  exact mul_le_mul_of_nonneg_left (hg' i) (hμ i)

end Family

theorem asymptotic {I : ℕ → Type} [∀ n, Fintype (I n)]
    (A : ∀ n, I n → Component p M δ η) (μ : ∀ n, I n → ℝ)
    (hp : Sufficient m p δ η) (hq : 0 < q)
    (hm : ∀ n i, 1/(2*q) ≤ μ n i)
    (X : ∀ n i, (A n i).Input)
    (he : Tendsto (fun n => test (A n) (μ n) (X n)) atTop (𝓝 0)) :
    ∃ g : ∀ n i, (A n i).T → ZMod p, (∀ n, g n ∈ unionCode (A n)) ∧
      Tendsto (fun n => loss (A n) (μ n) (X n) (g n)) atTop (𝓝 0) := by
  have hh (n : ℕ) : ∃ g ∈ unionCode (A n), test (A n) (μ n) (X n) < (tol/512)/(2*q) →
      loss (A n) (μ n) (X n) g ≤ (12+8*(M:ℝ)) * test (A n) (μ n) (X n) := by
    by_cases h : test (A n) (μ n) (X n) < (tol/512)/(2*q)
    · obtain ⟨g,hg,hg'⟩ := weighted_correction (A n) (μ n) hp hq (hm n) (X n) h
      exact ⟨g,hg,fun _ => hg'⟩
    · exact ⟨0,(unionCode (A n)).zero_mem,fun h' => (h h').elim⟩
  choose g hg hg' using hh
  refine ⟨g,hg,?_⟩
  have ht : 0 < (tol/512)/(2*q) := by unfold tol;positivity
  have hh' := he.const_mul (12+8*(M:ℝ))
  rw [mul_zero] at hh'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh'
    (Eventually.of_forall fun n => loss_nn _ _ (fun i => le_trans (by positivity) (hm n i)) _ _) ?_
  exact (he.eventually (gt_mem_nhds ht)).mono (fun n hn => hg' n hn)

end Component
end LinearTest.Repair

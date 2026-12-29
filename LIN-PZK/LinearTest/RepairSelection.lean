import LinearTest.RepairSource

/-!
# Restricting the original tests to a disjoint family of retained components

A selection consists of an injection of retained flags into the original
flag set. It preserves panel crossings and identifies the coordinates at
each selected vertex by a linear change of basis. The error bound is in
original units and uses no assumption on the distribution of bad panels.
-/
noncomputable section
namespace LinearTest.Repair
open Finset Star Flags Pruning
open scoped BigOperators Classical

variable {p M : ℕ} [Fact p.Prime] {δ η : ℝ} {I : Type}
variable (A : Source p) (C : I → Component p M δ η)

structure Selection where
  flag : (Σ i, (C i).F) ↪ A.F
  vert : ∀ i, (C i).V → A.V
  linear : ∀ i v, (C i).U v ≃ₗ[ZMod p] A.U (vert i v)
  crosses : ∀ i j, flag ⟨i,(C i).G.swap j⟩ = A.H.swap (flag ⟨i,j⟩)
  coord : ∀ i v, ∀ j ∈ (C i).G.star v, ∃ b : Bool,
    flag ⟨i,j⟩ = (A.C (vert i v)).index (b,move (linear i v) (((C i).S v).θ j))

def fraction (i : I) : ℝ := Fintype.card (C i).F / (Fintype.card A.F : ℝ)

namespace Selection
variable {A C} (S : Selection A C) (X : A.Input)

def restrict (i : I) : (C i).Input :=
  fun v => X (S.vert i v) ∘ move (S.linear i v)

theorem base (i : I) (j : (C i).F) :
    A.H.base (S.flag ⟨i,j⟩) = S.vert i ((C i).G.base j) := by
  obtain ⟨s,hs⟩ := S.coord i _ j ((C i).G.mem_star.mpr rfl)
  rw [hs]
  exact A.H.mem_star.mp (Subtype.property _)

theorem read (i : I) (j : (C i).F) :
    corners (C i).S (S.restrict X i) ((C i).G.base j) ((C i).G.tri j) = A.value X (S.flag ⟨i,j⟩) := by
  let v := (C i).G.base j
  have hj : j ∈ (C i).G.star v := (C i).G.mem_star.mpr rfl
  obtain ⟨s,hs⟩ := S.coord i v j hj
  rw [corners_read _ _ v _ hj,hs,Source.value,Source.evaluate_at]
  rfl

theorem opposite (i : I) (j : (C i).F) :
    (C i).G.disagree (corners (C i).S (S.restrict X i)) j =
      ind (A.value X (S.flag ⟨i,j⟩) ≠ A.value X (A.H.swap (S.flag ⟨i,j⟩))) := by
  have he := S.read X i ((C i).G.swap j)
  rw [S.crosses,(C i).G.tri_swap] at he
  rw [disagree,head,S.read X i j,he]

variable [Fintype I]

theorem sampling (f : ∀ i, (C i).F → ℝ) :
    (∑ i, fraction A C i * 𝔼 j, f i j) =
      (∑ u : Σ i, (C i).F, f u.1 u.2) / Fintype.card A.F := by
  rw [Fintype.sum_sigma,sum_div]
  apply sum_congr rfl
  intro i _
  simp only [fraction,div_mul_eq_mul_div,Fintype.card_mul_expect]

theorem restrict_rate (f : ∀ i, (C i).F → ℝ) (g : A.F → ℝ)
    (hg : ∀ j, 0 ≤ g j) (h : ∀ i j, f i j ≤ g (S.flag ⟨i,j⟩)) :
    (∑ i, fraction A C i * 𝔼 j, f i j) ≤ 𝔼 j, g j := by
  rw [sampling,Fintype.expect_eq_sum_div_card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hs : (∑ j ∈ univ.image S.flag, g j) ≤ ∑ j, g j :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => hg j)
  rw [sum_image S.flag.injective.injOn] at hs
  exact (sum_le_sum fun u _ => h u.1 u.2).trans hs

theorem glue_bound :
    (∑ i, fraction A C i * glueError (C i).S (S.restrict X i)) ≤ A.glueRate X := by
  unfold glueError Source.glueRate
  exact S.restrict_rate _ _ (fun _ => (ind_mem _).1) (fun i j => (S.opposite X i j).le)

theorem panel_bound :
    (∑ i, fraction A C i * (C i).G.panelError (S.restrict X i)) ≤ A.panelRate X := by
  rw [A.panel_eq]
  unfold panelError
  apply S.restrict_rate _ _ (fun _ => panelTest_nn _)
  intro i j
  rw [S.base]
  exact panel_move _ _

theorem test_bound :
    Component.test C (fraction A C) (S.restrict X) ≤ 2*A.glueRate X + 8*M*A.panelRate X := by
  unfold Component.test Component.err
  have h₁ := mul_le_mul_of_nonneg_left (S.glue_bound X) (by norm_num : (0:ℝ) ≤ 2)
  have h₂ := mul_le_mul_of_nonneg_left (S.panel_bound X) (by positivity : (0:ℝ) ≤ 8*(M:ℝ))
  simp only [mul_add,sum_add_distrib,mul_left_comm (fraction A C _) (2:ℝ),
    mul_left_comm (fraction A C _) (8*(M:ℝ)),← mul_sum]
  exact add_le_add h₁ h₂

def omitted : ℝ := 𝔼 j, ind (j ∉ Set.range S.flag)

theorem selected_mass :
    (∑ i, fraction A C i) = 1 - S.omitted := by
  let f := fun (i : I) (_ : (C i).F) => (1:ℝ)
  have hs := sampling (A:=A) (C:=C) f
  simp only [f,Fintype.expect_const] at hs
  simp only [mul_one] at hs
  rw [hs,omitted,Fintype.expect_eq_sum_div_card]
  have hn : (∑ u : Σ i, (C i).F, (1:ℝ)) =
      ∑ j, ind (j ∈ Set.range S.flag) := by
    rw [← sum_image S.flag.injective.injOn (f:=fun _ => (1:ℝ))]
    have he : univ.image S.flag = univ.filter (fun j => j ∈ Set.range S.flag) := by
      ext j
      simp [Set.mem_range]
    rw [he,sum_filter]
    exact sum_congr rfl fun j _ => by by_cases h : j ∈ Set.range S.flag <;> simp [ind,h]
  rw [hn,eq_sub_iff_add_eq,← add_div,← sum_add_distrib]
  have he (j : A.F) : ind (j ∈ Set.range S.flag) + ind (j ∉ Set.range S.flag) = 1 := by
    by_cases h : j ∈ Set.range S.flag <;> simp [ind,h]
  simp only [he,sum_const,card_univ,nsmul_eq_mul,mul_one]
  exact div_self (by positivity)

end Selection
end LinearTest.Repair

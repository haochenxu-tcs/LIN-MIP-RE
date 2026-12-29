import LinearTest.RepairWalk

/-! # Deriving (H6) and (H7) on arbitrary retained ordered flags. -/
noncomputable section
namespace LinearTest.Repair.Flags
open Finset
open scoped Classical BigOperators
variable {F V E T : Type} [Fintype F] [Fintype V] (G : Flags F V E T)
variable {β ξ : ℝ}

def incident (b : F → ℝ) (v : V) := G.avg v b
def opposite (b : F → ℝ) (v : V) := G.avg v (fun i => b (G.flip (G.swap i)))

omit [Fintype V] in
theorem incident_bounds (b : F → ℝ) (h : ∀ i, b i ∈ Set.Icc (0:ℝ) 1) (v : V) :
    G.incident b v ∈ Set.Icc (0:ℝ) 1 :=
  ⟨expect_nonneg fun i _ => (h i).1,expect_le (G.star_pos v) fun i _ => (h i).2⟩

theorem h6_link (hu : G.Upper β) (hb : 0 ≤ β) (b : F → ℝ)
    (hp : G.Panel b) (h : ∀ i, b i ∈ Set.Icc (0:ℝ) 1) :
    (𝔼 i, b i * b (G.flip i)) ≤ (∑ v, G.μ v * (G.incident b v)^2) + β * (𝔼 i, b i) := by
  have hi (v : V) : G.avg v (fun i => b i * b (G.flip i)) ≤ (G.avg v b)^2 + β * G.avg v b := by
    have h1 : G.avg v (fun i => (b i)^2) ≤ G.avg v b := by
      apply expect_le_expect
      intro i _
      rw [pow_two]
      exact mul_le_of_le_one_right (h i).1 (h i).2
    linarith only [hu v _ hp,mul_le_mul_of_nonneg_left h1 hb,mul_nonneg hb (sq_nonneg (G.avg v b))]
  have hh := sum_le_sum (s := univ) (fun v _ => mul_le_mul_of_nonneg_left (hi v) (G.μ_nn v))
  simp only [mul_add,mul_left_comm (G.μ _) β,sum_add_distrib,← mul_sum,G.tower] at hh
  exact hh

theorem h7_link (hu : G.Upper β) (hb : 0 ≤ β) (b : F → ℝ)
    (hp : G.Panel b) (h : ∀ i, b i ∈ Set.Icc (0:ℝ) 1) :
    (∑ v, G.μ v * (G.incident b v * G.opposite b v)) ≤
      2 * (𝔼 i, G.incident b (G.base i) * G.incident b (G.head i)) + β * (𝔼 i, b i) := by
  let f := G.incident b
  let g := fun i => f (G.head i)
  have hg : G.Panel g := fun _ _ he => congrArg f (G.head_edge he)
  have hgi (i) : g i ∈ Set.Icc (0:ℝ) 1 := G.incident_bounds _ h _
  have he := sum_le_sum (s := univ) (fun v _ => mul_le_mul_of_nonneg_left
    (G.cross hu hb v g b hg hp (fun i => (hgi i).1) (fun i => (h i).1)) (G.μ_nn v))
  have hdiv (v : V) : G.avg v g * G.avg v b = f v * G.avg v g := mul_comm _ _
  simp only [mul_add,mul_left_comm (G.μ _) (2:ℝ),mul_left_comm (G.μ _) (β/2),
    sum_add_distrib,← mul_sum,G.tower,hdiv,G.tower_mul] at he
  have db : (𝔼 i, (b i)^2) ≤ 𝔼 i, b i := by
    apply expect_le_expect
    intro i _
    rw [pow_two]
    exact mul_le_of_le_one_right (h i).1 (h i).2
  have dg : (𝔼 i, (g i)^2) ≤ 𝔼 i, b i := by
    have h1 : (𝔼 i, (g i)^2) ≤ 𝔼 i, g i := by
      apply expect_le_expect
      intro i _
      rw [pow_two]
      exact mul_le_of_le_one_right (hgi i).1 (hgi i).2
    refine h1.trans (le_of_eq ?_)
    exact (G.swap_expect (fun i => f (G.base i))).trans
      ((G.tower_base f).symm.trans (G.tower b))
  have ht : (∑ v, G.μ v * (G.incident b v * G.opposite b v)) =
      (𝔼 i, g i * b (G.flip i)) := by
    unfold opposite
    rw [G.tower_mul]
    apply Fintype.expect_equiv G.swap
    intro i
    simp only [g,G.head_swap]
    rfl
  rw [ht]
  apply he.trans
  refine add_le_add le_rfl ?_
  linarith only [mul_le_mul_of_nonneg_left (add_le_add dg db) hb]

theorem h7_walk (hw : G.Walk (β/(1-β))) (hb : 0 ≤ β) (hb' : β < 1/2)
    (b : F → ℝ) (h : ∀ i, b i ∈ Set.Icc (0:ℝ) 1) :
    (𝔼 i, G.incident b (G.base i) * G.incident b (G.head i)) ≤
      (𝔼 i, b i)^2 + β / (1-β) * (𝔼 i, b i) := by
  have h1 : (𝔼 i, G.incident b (G.base i)) = 𝔼 i, b i := (G.tower_base _).symm.trans (G.tower b)
  have h2 : (𝔼 i, (G.incident b (G.base i))^2) ≤ 𝔼 i, b i := by
    rw [← h1]
    apply expect_le_expect
    intro i _
    rw [pow_two]
    have hi := G.incident_bounds b h (G.base i)
    exact mul_le_of_le_one_right hi.1 hi.2
  exact (hw _).trans (add_le_add (le_of_eq (congrArg (·^2) h1))
    (mul_le_mul_of_nonneg_left h2 (div_nonneg hb (by linarith))))

variable [Nonempty F]

theorem zero_potential (hu : G.Upper β) (hc : G.Connected)
    (hb : 0 ≤ β) (hb' : β < 1/16)
    (hξ : 0 < ξ) (hξ' : 2*(β/(1-β)) + β < ξ/256)
    (b : F → ℝ) (hp : G.Panel b) (h : ∀ i, b i ∈ Set.Icc (0:ℝ) 1)
    (hd : (𝔼 i, b i)/4 ≤ 𝔼 i, b i * b (G.flip i))
    (ho : ∀ v, 1/16 ≤ G.incident b v → ξ ≤ G.opposite b v)
    (hs : (𝔼 i, b i) < ξ/512) : (𝔼 i, b i) = 0 := by
  have hβ : β < 1/2 := by linarith
  exact Pruning.terminal G.μ (G.incident b) (G.opposite b) G.μ_nn
    (G.incident_bounds b h) (fun _ => expect_nonneg fun _ _ => (h _).1)
    hξ hb' hξ' (G.tower b) hd (G.h6_link hu hb b hp h) ho (G.h7_link hu hb b hp h)
    (G.h7_walk (G.walk hu hb hβ hc) hb hβ b h) hs

end LinearTest.Repair.Flags

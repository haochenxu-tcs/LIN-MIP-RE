import LinearTest.StarCentral
import Mathlib.Data.Int.Interval

/-! # A linear defect bound for central and shear third differences -/
noncomputable section
namespace LinearTest.Star
open Finset
open scoped BigOperators Classical

theorem union_cost {Ω I : Type} [Fintype Ω] {p : ℕ} (s : Finset I)
    (f : Ω → ZMod p) (g : I → Ω → ZMod p)
    (h : ∀ x, (∀ i ∈ s, g i x = 0) → f x = 0) :
    cost f ≤ ∑ i ∈ s, cost (g i) := by
  simp only [cost, ← expect_sum_comm]
  refine expect_le_expect fun x _ => ?_
  by_cases hf : f x = 0
  · simpa [nz,hf] using (sum_nonneg (s := s) (fun i _ => nz_nn (g i x)))
  have hg : ¬ (∀ i ∈ s, g i x = 0) := fun hh => hf (h x hh)
  push_neg at hg
  obtain ⟨i,hi,hh⟩ := hg
  have he := single_le_sum (s := s) (fun j _ => nz_nn (g j x)) hi
  exact (show nz (f x) ≤ nz (g i x) by simp [nz,hf,hh]).trans he

theorem cost_zero {Ω : Type} [Fintype Ω] {p : ℕ} :
    cost (0 : Ω → ZMod p) = 0 := by simp [cost,nz]

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    {X Y : W V p → ZMod p}

theorem line_cost (hY : Line Y) (a b : ZMod p) (X : W V p → ZMod p) :
    cost (delta (line a) (delta (line b) X)) ≤ 4 * cost (X-Y) := by
  have he : delta (line a) (delta (line b) Y) = 0 := by
    funext x
    change Y (line b (line a x)) - Y (line a x) - (Y (line b x) - Y x) = 0
    linear_combination hY b a x
  have hb := cost_delta (line_perm b) (X-Y)
  have ha := cost_delta (line_perm a) (delta (line b) (X-Y))
  apply le_trans _ (show cost (delta (line a) (delta (line b) (X-Y))) ≤ _ by linarith only [ha,hb])
  rw [delta_sub,delta_sub,he,sub_zero]

theorem central_cost (hp : 12 < p) (hX : Row X) (hY : Line Y) (v : V) :
    cost (diff (center v) 3 X) ≤ 360 * cost (X-Y) := by
  let s : Finset (ℤ × ℤ × ℤ) := Icc (-2) 2 ×ˢ Icc (-1) 1 ×ˢ Icc (-2) 3
  let E := delta (line (-1)) (delta (line 1) X)
  let g (w : ℤ × ℤ × ℤ) := E ∘ grid v w.1 w.2.1 w.2.2
  have hs : s.card = 90 := by norm_num [s,card_product,Int.card_Icc]; decide
  apply (union_cost s _ g ?_).trans
  · simp only [g,cost_comp (grid_perm _ _ _ _),sum_const,hs,nsmul_eq_mul]
    norm_num [E]
    linarith only [line_cost hY (-1) 1 X]
  intro x h
  apply grid_zero hp hX
  intro a b c h1 h2 h3 h4 h5 h6
  exact h (a,b,c) (by simp [s,h1,h2,h3,h4,h5,h6])

end LinearTest.Star

import Advance.PathDirectCosts

/-! # Cutting the guard budget into finitely many profile errors and
the label comparison at the actual correlated address -/
noncomputable section
set_option maxHeartbeats 320000
namespace LinearTest.Framing
open Finset Filter Equiv ChartsRecovery BitGame BitGame.ExternalPorts Draw Draw.Plan ExpanderMass
open scoped BigOperators Classical Topology

section
variable {B Ω X K J : Type} [CommGroup B] {p : ℕ} [Fact p.Prime]
    (n : ℕ) (D : X → Patch Ω B p) (Y : K → Perm X) (a : K → X → MulAut B)
    (lab : J → X → B) (b : J) (w : Test.W K)

theorem directGuard_split (x : X) :
    directGuard n D Y a lab b w x ≤
      (if ¬sameProfile n D Y a w x then (1:ℝ) else 0) + guardMiss Y a lab b w x := by
  unfold directGuard guardMiss
  by_cases hs : sameProfile n D Y a w x
  · simp only [hs,true_and,not_true_eq_false,if_false,zero_add]; exact le_rfl
  · simp only [hs,false_and,not_false_eq_true,if_true,if_false]
    split <;> norm_num

theorem directGuard_mean [Fintype X] :
    (𝔼 x, directGuard n D Y a lab b w x) ≤
      density {x | ¬sameProfile n D Y a w x} + (𝔼 x, guardMiss Y a lab b w x) := by
  rw [dens,← expect_add_distrib]
  exact expect_le_expect fun x _ => directGuard_split n D Y a lab b w x

end

section Weighted
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

theorem guard_combine (w : I → ℝ) (k : ℕ) (d : I → J → K → ℝ) (b : I → ℝ) :
    (∑ i, w i * (k * (∑ j, ∑ t, d i j t) + b i)) =
      k * (∑ j, ∑ t, ∑ i, w i * d i j t) + ∑ i, w i * b i := by
  simp only [mul_add,sum_add_distrib]
  congr 1
  simp_rw [mul_left_comm (w _) (k:ℝ),← mul_sum]
  congr 1
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

end Weighted

variable {r k p : ℕ} {O : Type} [Fintype O] [Fact p.Prime]
    {P : Plan r k O} {S : P.Points p} (G : Geometry S) (A : Connection G) (V : O → Shape r)

theorem guard_one (j : G.I) (z : P.target.Ω) (i : Fin (P.target.ar z)) :
    (∑ t : Ground r, 𝔼 x, directGuard k (G.patch j) (G.perm j) (A j) (G.lab j)
      (P.target.name z i) (guardWord (V (P.target.ty (P.target.name z i))) t) x) ≤
    (∑ t : Ground r, ∑ o : O, density {x | ¬sameProfile k (G.patch j)
      (G.perm j) (A j) (guardWord (V o) t) x}) +
    (∑ t : Ground r, 𝔼 x, guardMiss (G.perm j) (A j) (G.lab j)
      (P.target.name z i) (guardWord (V (P.target.ty (P.target.name z i))) t) x) := by
  rw [← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  refine (directGuard_mean k (G.patch j) (G.perm j) (A j) (G.lab j)
    (P.target.name z i) (guardWord (V (P.target.ty (P.target.name z i))) t)).trans ?_
  exact add_le_add (single_le_sum (f:=fun o => density {x | ¬sameProfile k (G.patch j)
    (G.perm j) (A j) (guardWord (V o) t) x}) (fun _ _ => density_nonneg _) (mem_univ _)) le_rfl

theorem directCuts_bound_fixed {δ C : ℝ} (h : G.Valid δ C) :
    directCuts G A V ≤
    k * (∑ t : Ground r, ∑ o, profileCost G A (guardWord (V o) t)) + labelCuts G A V := by
  unfold directCuts profileCost labelCuts weighted
  rw [← guard_combine]
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (h.nn j)
  have h' := expect_le_expect (s := univ) (fun z _ => sum_le_sum
    (s := univ) (fun i _ => guard_one G A V j z i))
  simpa only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    expect_add_distrib,Fintype.expect_const,Plan.target] using h'

omit [Fintype O] in
theorem directCuts_nn {δ C : ℝ} (h : G.Valid δ C) : 0 ≤ directCuts G A V := by
  exact sum_nonneg fun j _ => mul_nonneg (h.nn j) (expect_nonneg fun _ _ =>
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => expect_nonneg fun _ _ => directGuard_nn ..)

end LinearTest.Framing

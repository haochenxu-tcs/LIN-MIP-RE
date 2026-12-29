import Advance.PathDirectCosts
import Advance.PathDirectFrame

/-! # The finite offset list controls all actual profile mismatches

The union is over offsets, never over addresses or over the labels of a
growing rank group. Repeated occurrences impose no independence condition. -/
noncomputable section
set_option maxHeartbeats 240000
namespace LinearTest.Framing
open Finset Filter Equiv ChartsRecovery BitGame BitGame.ExternalPorts Draw Draw.Plan ExpanderMass
open scoped BigOperators Classical Topology

section
variable {B Ω X K J Z : Type} [CommGroup B] {p : ℕ} [Fact p.Prime]
    (n : ℕ) (D : X → Patch Ω B p) (Y : K → Perm X) (a : K → X → MulAut B)
    (F : Finset Z) (v : Z → Test.W K) (q : Probe K J)

theorem mismatch_list (h : ∀ i, ∃ z ∈ F, (q.u i).1 = v z) (x : X) :
    directMismatch n D Y a q x ≤ ∑ z ∈ F,
      if ¬sameProfile n D Y a (v z) x then (1:ℝ) else 0 := by
  unfold directMismatch
  split
  · exact sum_nonneg fun _ _ => by split <;> norm_num
  next hn =>
    push_neg at hn
    obtain ⟨i,hi⟩ := hn
    obtain ⟨z,hz,he⟩ := h i
    rw [he] at hi
    have ht := single_le_sum (s:=F) (f:=fun z =>
      if ¬sameProfile n D Y a (v z) x then (1:ℝ) else 0)
      (fun _ _ => by dsimp only; split <;> norm_num) hz
    simpa only [if_pos hi] using ht

theorem mismatch_density [Fintype X] (h : ∀ i, ∃ z ∈ F, (q.u i).1 = v z) :
    (𝔼 x, directMismatch n D Y a q x) ≤ ∑ z ∈ F, density {x | ¬sameProfile n D Y a (v z) x} := by
  simp_rw [dens]
  rw [← expect_sum_comm]
  exact expect_le_expect fun x _ => mismatch_list n D Y a F v q h x

end

variable {r k p : ℕ} {O : Type} [Fact p.Prime]
    {P : Plan r k O} {S : P.Points p} (G : Geometry S) (A : Connection G)

theorem directPaths_bound {δ C : ℝ} (h : G.Valid δ C)
    {F : Finset (Fin r → ℤ)} (hF : P.Fixed F) :
    directPaths G A ≤ ∑ z ∈ F, profileCost G A (translate z) := by
  unfold directPaths profileCost weighted
  rw [sum_comm (s:=F)]
  apply sum_le_sum
  intro j _
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (h.nn j)
  apply expect_le univ_nonempty
  intro z _
  exact mismatch_density k (G.patch j) (G.perm j) (A j) F translate (chart (P.probe z))
    (fun i => ⟨P.step z i,hF z i,rfl⟩)

theorem directPaths_nn {δ C : ℝ} (h : G.Valid δ C) : 0 ≤ directPaths G A := by
  refine sum_nonneg fun j _ => mul_nonneg (h.nn j) (expect_nonneg fun _ _ =>
    expect_nonneg fun _ _ => ?_)
  unfold directMismatch
  split <;> norm_num

end LinearTest.Framing

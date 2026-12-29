import Recovery.AlgebraExtract
import Recovery.AlgebraPassage

/-! # Quantitative orthogonalization of a finite family

This is a two-parameter version of the estimates in ALT Proposition 3.5.
The parameters are the cutoff scale and the logarithmic reweighting budget.
-/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset StackMaps
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {I J n m : Type} [Fintype I] [Fintype J] [Nonempty J]
  [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  {q : I → Matrix m m ℂ} {B : I → Matrix m n ℂ}

def totalDefect (u : J → unitaryGroup m ℂ) (q : I → Matrix m m ℂ) :=
  ∑ i, defect u u (q i)

theorem total_nonneg (u : J → unitaryGroup m ℂ) (q : I → Matrix m m ℂ) :
    0 ≤ totalDefect u q := sum_nonneg fun _ _ => defect_nonneg _ _ _

theorem StackMaps.pass_family [DecidableEq I] (h : StackMaps q B)
    (hq : ∀ i, Projection (q i)) (u : J → unitaryGroup m ℂ) :
    ∃ v : J → unitaryGroup n ℂ, (∀ j i, Commute (v j).val (block B i)) ∧
      defect u v (columnMap B) ≤ totalDefect u q ∧
      ∀ Z : Matrix n m ℂ, Projection (Zᴴ*Z) →
        totalDefect u (fun i => B i * Z) ≤ 2 * totalDefect u q + 2 * defect u v Z := by
  choose v hc hl hr using fun j => h.passage hq (u j)
  refine ⟨v,hc,?_,fun Z hz => ?_⟩
  · rw [defect,totalDefect]
    simp only [defect,← Finset.sum_div]
    rw [sum_comm (s:=univ (α:=I))]
    exact div_le_div_of_nonneg_right (sum_le_sum fun j _ => hl j) (by positivity)
  · simp only [totalDefect,defect,← Finset.sum_div,← mul_div_assoc,← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hh := sum_le_sum (s:=univ) fun j _ => hr j Z hz
    simp only [bracket,sum_add_distrib,← Finset.mul_sum] at hh
    rw [sum_comm (f:=fun j i => ‖(u j).val*(q i)-q i*(u j).val‖^2),
      sum_comm (f:=fun j i => ‖(u j).val*(B i*Z)-B i*Z*(u j).val‖^2)] at hh
    exact hh

def bound (a t s : ℝ) :=
  2*s + 2 * (2 * Real.exp (4*t) * (((2*a^8+8)*s + a^12/2) / a^10) + 32 / Real.sqrt t)

theorem orthogonalize [DecidableEq I] (hq : ∀ i, Projection (q i))
    (hsize : (∑ i, (q i).trace.re) ≤ 3 * Fintype.card m)
    (u : J → unitaryGroup m ℂ) {s a t : ℝ} (hs : totalDefect u q ≤ s)
    (ha : 0 < a) (ht : 1 ≤ t) :
    ∃ V : I → Matrix m m ℂ, Orthogonalizes q V ∧
      (1-∑ i, initialProj V i).trace.re ≤ deficiency (positive_sum hq) + 3*a * Fintype.card m ∧
      totalDefect u V ≤ bound a t s ∧ totalDefect u (initialProj V) ≤ 4 * bound a t s := by
  classical
  obtain ⟨N,ft,de,B,hb,hr⟩ := stack_maps q hq
  have hn : Fintype.card N ≤ 3 * Fintype.card m := by
    rw [hr]
    have htr (i : I) := (hq i).trace_rank
    simp only [htr] at hsize
    exact_mod_cast hsize
  obtain ⟨v,hc,hl,hw⟩ := hb.pass_family hq u
  obtain ⟨Z,hz,he,htr,hd⟩ := cutoff_and_edit u v hn (block B) (hb.initial hq) hb.disjoint
    hb.partition hc (columnMap B) ha ht
  obtain ⟨hV,hP⟩ := hb.extract hq hz he
  rw [hb.shortfall_eq hq] at htr
  have hbnd : totalDefect u (fun i => B i * Z) ≤ bound a t s := by
    refine (hw Z hz).trans (add_le_add (mul_le_mul_of_nonneg_left hs (by norm_num))
      (mul_le_mul_of_nonneg_left (hd.trans ?_) (by norm_num)))
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl
    exact div_le_div_of_nonneg_right (add_le_add
      (mul_le_mul_of_nonneg_left (hl.trans hs) (by positivity)) le_rfl) (by positivity)
  refine ⟨fun i => B i * Z,hV,?_,hbnd,?_⟩
  · rw [hP];exact htr
  · exact (hV.initial_energy u).trans (mul_le_mul_of_nonneg_left hbnd (by norm_num))

end LinearTest.Internal.Improvement

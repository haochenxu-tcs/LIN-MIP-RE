import LinearTest.DecompCut
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # From cuts to the gradients of indicator vectors. -/
noncomputable section
namespace LinearTest.Smooth
open ExpanderMass Decomp Equiv Finset
open scoped Classical symmDiff
variable {I X : Type} [Fintype I] [Fintype X]

def mass (s : Set X) := ((points s).card : ℝ)
def cost (σ : I → Perm X) (s : Set X) := ∑ i, mass (boundary (σ i) s)

theorem mass_nonneg (s : Set X) : 0 ≤ mass s := Nat.cast_nonneg _
theorem mass_eq (s : Set X) : mass s = ∑ x, if x ∈ s then (1:ℝ) else 0 := by
  simp [mass,points,← sum_filter]

theorem cost_eq (σ : I → Perm X) (s : Set X) :
    cut σ s = cost σ s / Fintype.card X := by
  simp only [cut,cost,density,mass,sum_div]

theorem mass_diff (s t : Set X) : mass s ≤ mass t + mass (t ∆ s) := by
  rw [mass_eq,mass_eq,mass_eq,←sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  by_cases h : x ∈ s <;> by_cases k : x ∈ t <;> simp [Set.mem_symmDiff,h,k]

abbrev Vec (X : Type) := EuclideanSpace ℂ X
def move (p : Perm X) : Vec X ≃ₗᵢ[ℂ] Vec X :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ p
def mark (s : Set X) : Vec X :=
  (WithLp.equiv 2 (X → ℂ)).symm fun x => if x ∈ s then 1 else 0

omit [Fintype X] in
theorem mark_ap (s : Set X) (x : X) : mark s x = if x ∈ s then 1 else 0 := rfl
theorem move_ap (p : Perm X) (f : Vec X) (x : X) : move p f x = f (p.symm x) := rfl

theorem vec_sq (f : Vec X) : ‖f‖^2 = ∑ x, ‖f x‖^2 := PiLp.norm_sq_eq_of_L2 _ f

theorem mark_sq (s : Set X) : ‖mark s‖^2 = mass s := by
  rw [vec_sq,mass_eq]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : x ∈ s <;> simp [mark_ap,h]

theorem mark_law (p q r : Perm X) (s : Set X) (h : ∀ x ∈ s, p (q x) = r x) :
    move p (move q (mark s)) = move r (mark s) := by
  ext x
  have he : q.symm (p.symm x) ∈ s ↔ r.symm x ∈ s := by
    constructor
    · intro hx
      have ha := (h _ hx).symm
      rw [apply_symm_apply,apply_symm_apply] at ha
      rwa [r.symm_apply_eq.mpr ha.symm]
    · intro hx
      have ha := h _ hx
      rw [apply_symm_apply] at ha
      rwa [p.symm_apply_eq.mpr ha.symm,symm_apply_apply]
  simp only [move_ap,mark_ap,he]

theorem grad_eq (p : Perm X) (f : Vec X) :
    ‖move p f - f‖^2 = ∑ x, ‖f x - f (p x)‖^2 := by
  rw [vec_sq,← Equiv.sum_comp p]
  refine sum_congr rfl fun x _ => ?_
  rw [PiLp.sub_apply,move_ap,p.symm_apply_apply]

theorem grad_mark [Nonempty X] (p : Perm X) (s : Set X) :
    ‖move p (mark s) - mark s‖^2 = 2 * mass (boundary p s) := by
  have h : mass (boundary p sᶜ) = mass (boundary p s) :=
    (div_left_inj' (show (Fintype.card X : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr Fintype.card_ne_zero)).mp (edge_balance s p)
  rw [grad_eq,two_mul,←h]
  nth_rw 2 [h]
  rw [mass_eq,mass_eq,←sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases hm : x ∈ s <;> by_cases hp : p x ∈ s <;> simp [boundary,mark_ap,hm,hp]

end LinearTest.Smooth

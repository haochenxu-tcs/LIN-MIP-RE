import LinearTest.AtomMatrix
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Matrix.Rank

/-!
# Cyclic colors and diagonal matrices (P §2.3)

For a fixed positive modulus the distinct roots of unity have a positive
minimum squared separation. The estimates below count actual points in
the basis of a diagonal matrix, so applying them to a numbered atom
counts each value with its full rank multiplicity.
-/

noncomputable section
namespace LinearTest.Atom
open Matrix Finset
open scoped BigOperators Matrix ComplexConjugate
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {p : ℕ} [NeZero p]

theorem char_norm (z : ZMod p) : ‖ZMod.stdAddChar z‖ = 1 := Circle.norm_coe _

theorem char_eq_one (z : ZMod p) : ZMod.stdAddChar z = 1 ↔ z = 0 := by
  rw [← (ZMod.stdAddChar (N := p)).map_zero_eq_one]
  exact ZMod.injective_stdAddChar.eq_iff

private def gap (z : ZMod p) : ℝ :=
  if z = 0 then 1 else ‖ZMod.stdAddChar z - 1‖^2

def sep (p : ℕ) [NeZero p] : ℝ :=
  (univ.image (gap (p := p))).min' (univ_nonempty.image _)

theorem sep_pos (p : ℕ) [NeZero p] : 0 < sep p := by
  obtain ⟨z,_,hz⟩ := mem_image.mp (min'_mem (univ.image (gap (p := p))) (univ_nonempty.image _))
  rw [sep, ← hz, gap]
  split
  · exact one_pos
  · rename_i hn
    exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (mt (char_eq_one _).mp hn))) _

theorem sep_le {z : ZMod p} (hz : z ≠ 0) : sep p ≤ ‖ZMod.stdAddChar z - 1‖^2 := by
  have h : sep p ≤ gap z := min'_le _ _ (mem_image_of_mem _ (mem_univ z))
  rwa [gap, if_neg hz] at h

private theorem char_unit (z : ZMod p) : ZMod.stdAddChar z * star (ZMod.stdAddChar z) = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, char_norm]
  simp

variable {X : Type} [Fintype X] [DecidableEq X]

def phase (f : X → ZMod p) : ↥(unitaryGroup X ℂ) := by
  let v : X → ℂ := fun x => ZMod.stdAddChar (f x)
  refine ⟨diagonal v, ?_, ?_⟩
  · change (diagonal v)ᴴ * diagonal v = 1
    rw [diagonal_conjTranspose,diagonal_mul_diagonal]
    convert diagonal_one (n := X) (α := ℂ) using 2
    funext x
    rw [Pi.star_apply, mul_comm]
    exact char_unit _
  · change diagonal v * (diagonal v)ᴴ = 1
    rw [diagonal_conjTranspose,diagonal_mul_diagonal]
    convert diagonal_one (n := X) (α := ℂ) using 2
    funext x
    exact char_unit _

theorem phase_val (f : X → ZMod p) :
    (phase f).val = diagonal fun x => ZMod.stdAddChar (f x) := rfl

theorem phase_zero : phase (0 : X → ZMod p) = 1 := by
  apply Subtype.ext
  rw [phase_val]
  simp only [Pi.zero_apply, AddChar.map_zero_eq_one, diagonal_one]
  rfl

theorem phase_add (f g : X → ZMod p) : phase (f+g) = phase f * phase g := by
  apply Subtype.ext
  change (phase (f+g)).val = (phase f).val * (phase g).val
  simp only [phase_val, Pi.add_apply, AddChar.map_add_eq_mul, diagonal_mul_diagonal]

theorem phase_mul (c : ZMod p) (f : X → ZMod p) : phase (c • f) = phase f ^ c.val := by
  have h (n : ℕ) : phase (n • f) = phase f ^ n := by
    induction n with
    | zero => rw [zero_smul,phase_zero,pow_zero]
    | succ n ih => rw [succ_nsmul,phase_add,ih,pow_succ]
  rw [← h]
  congr 1
  funext x
  simp only [Pi.smul_apply, smul_eq_mul, nsmul_eq_mul,ZMod.natCast_zmod_val]

theorem phase_list (l : List (ZMod p × (X → ZMod p))) :
    phase ((l.map (fun a => a.1 • a.2)).sum) =
      (l.map (fun a => phase a.2 ^ a.1.val)).prod := by
  induction l with
  | nil => exact phase_zero
  | cons a l ih => rw [List.map_cons,List.map_cons,List.sum_cons,List.prod_cons,phase_add,phase_mul,ih]

theorem phase_mass (f : X → ZMod p) :
    ((phase f).val - 1).rank = (univ.filter fun x => f x ≠ 0).card := by
  classical
  rw [phase_val, ← diagonal_one, diagonal_sub,rank_diagonal,Fintype.card_subtype]
  simp only [Ne,sub_eq_zero,char_eq_one]

theorem phase_dist (f : X → ZMod p) :
    ‖(phase f).val - 1‖^2 = ∑ x, ‖ZMod.stdAddChar (f x) - 1‖^2 := by
  rw [phase_val, ← diagonal_one, diagonal_sub,HS.sq_entries]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single i]
  · rw [diagonal_apply_eq]
  · intro j _ hj
    simp [diagonal_apply_ne _ hj.symm]
  · simp

theorem phase_error (f : X → ZMod p) :
    sep p * ((univ.filter fun x => f x ≠ 0).card : ℝ) ≤ ‖(phase f).val - 1‖^2 := by
  rw [phase_dist, mul_comm, ← nsmul_eq_mul, ← sum_const]
  refine (sum_le_sum (s := univ.filter fun x => f x ≠ 0)
    (f := fun _ => sep p) (g := fun x => ‖ZMod.stdAddChar (f x) - 1‖^2)
    (fun x hx => sep_le (mem_filter.mp hx).2)).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)

end LinearTest.Atom

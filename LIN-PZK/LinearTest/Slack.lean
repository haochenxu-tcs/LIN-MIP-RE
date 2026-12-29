import LinearTest.Game
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Tactic.Linarith

/-!
# An open certificate for subnormalized measurements in P §6

Use the strict row diagonal dominance of the remaining effect. Replacing
complex moduli by the sum of the absolute values of the real and imaginary
parts makes each comparison rational on rational input. Gershgorin's theorem
certifies positivity of the remaining effect.
-/

noncomputable section
namespace LinearTest.Slack
open Game Matrix Finset
open scoped Matrix Kronecker ComplexOrder

variable {D X E : Type} [Fintype D] [DecidableEq D] [Fintype X]
  [Fintype E] [DecidableEq E]

/-- Unassigned measurement effect. -/
def rest (M : X → Matrix D D ℂ) : Matrix D D ℂ :=
  1 - ∑ x, (M x)ᴴ * M x

/-- Strict diagonal dominance with an entrywise rational comparison. -/
def Good (M : X → Matrix D D ℂ) : Prop :=
  ∀ i, (∑ j, if i = j then 0 else |(rest M i j).re| + |(rest M i j).im|) <
    (rest M i i).re

theorem good_of_sum {M : X → Matrix D D ℂ} {c : ℝ}
    (hs : ∑ x, (M x)ᴴ * M x = c • (1 : Matrix D D ℂ)) (hc : c < 1) : Good M := by
  intro i
  have he (j : D) :
      (if i = j then 0 else |(rest M i j).re| + |(rest M i j).im|) = 0 := by
    by_cases h : i = j <;> simp [rest, hs, h, Matrix.one_apply]
  simp only [he, sum_const_zero]
  simp only [rest, hs, sub_apply, smul_apply, one_apply_eq,
    Complex.sub_re, Complex.one_re, Complex.smul_re, smul_eq_mul, mul_one]
  exact sub_pos.mpr hc

theorem continuous_rest {Z : Type*} [TopologicalSpace Z] (M : Z → X → Matrix D D ℂ)
    (hc : ∀ x i j, Continuous fun z => M z x i j) (i j : D) :
    Continuous fun z => rest (M z) i j := by
  simp only [rest, sub_apply, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply]
  refine continuous_const.sub (continuous_finset_sum _ fun x _ => ?_)
  exact continuous_finset_sum _ fun k _ => (hc x k i).star.mul (hc x k j)

theorem isOpen_good {Z : Type*} [TopologicalSpace Z] (M : Z → X → Matrix D D ℂ)
    (hc : ∀ x i j, Continuous fun z => M z x i j) :
    IsOpen {z | Good (M z)} := by
  unfold Good
  rw [Set.setOf_forall]
  refine isOpen_iInter_of_finite fun i => isOpen_lt ?_
    (Complex.continuous_re.comp (continuous_rest M hc i i))
  refine continuous_finset_sum _ fun j _ => ?_
  by_cases h : i = j
  · simp only [if_pos h]
    exact continuous_const
  · simp only [if_neg h]
    exact (Complex.continuous_re.comp (continuous_rest M hc i j)).abs.add
      (Complex.continuous_im.comp (continuous_rest M hc i j)).abs

theorem rest_hermitian (M : X → Matrix D D ℂ) : (rest M).IsHermitian := by
  simp only [Matrix.IsHermitian, rest, conjTranspose_sub, conjTranspose_one,
    conjTranspose_sum, conjTranspose_mul, conjTranspose_conjTranspose]

/-- A Gershgorin radius is bounded above by the rational row expression. -/
theorem radius (A : Matrix D D ℂ) (i : D) :
    (∑ j ∈ univ.erase i, ‖A i j‖) ≤
    ∑ j, if i = j then 0 else |(A i j).re| + |(A i j).im| := by
  let f := fun j => if i = j then 0 else |(A i j).re| + |(A i j).im|
  have he : ∑ j ∈ univ.erase i, f j = ∑ j, f j := by
    rw [sum_erase_eq_sub (mem_univ i)]
    simp [f]
  refine le_trans ?_ he.le
  refine sum_le_sum fun j hj => ?_
  have hij := (mem_erase.mp hj).1.symm
  simp only [f, if_neg hij]
  exact Complex.norm_le_abs_re_add_abs_im _

/-- Strict positivity of every eigenvalue, with the empty index type
allowed. No floating-point decision or spectral comparison is used in Good. -/
theorem eigenvalue_pos {M : X → Matrix D D ℂ} (h : Good M) (k : D) :
    0 < (rest_hermitian M).eigenvalues k := by
  let H := rest_hermitian M
  have he : Module.End.HasEigenvalue (Matrix.toLin' (rest M)) (H.eigenvalues k : ℂ) := by
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := ⇑(H.eigenvectorBasis k)) ⟨?_, ?_⟩
    · rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, H.mulVec_eigenvectorBasis]
      funext i
      simp [Complex.real_smul]
    · intro hz
      exact H.eigenvectorBasis.orthonormal.ne_zero k (PiLp.ext fun i => congrFun hz i)
  obtain ⟨i, hi⟩ := eigenvalue_mem_ball he
  rw [mem_closedBall_iff_norm'] at hi
  have ht := (Complex.re_le_norm _).trans (hi.trans (radius (rest M) i))
  have hlt := ht.trans_lt (h i)
  rw [Complex.sub_re, Complex.ofReal_re] at hlt
  exact (sub_lt_self_iff _).mp hlt

theorem rest_pos {M : X → Matrix D D ℂ} (h : Good M) : (rest M).PosSemidef :=
  (rest_hermitian M).posSemidef_of_eigenvalues_nonneg fun k => (eigenvalue_pos h k).le


/-- Give all unused positive mass to one outcome, retaining the original
answer alphabet. The same completed measurement works for every predicate. -/
theorem complete [Nonempty X] {M : X → Matrix D D ℂ} (h : Good M) :
    ∃ P : Game.POVM D X, ∀ x, (P.effect x - (M x)ᴴ * M x).PosSemidef := by
  classical
  obtain ⟨t⟩ := ‹Nonempty X›
  let d := fun x => if x = t then rest M else 0
  have hd (x : X) : (d x).PosSemidef := by
    unfold d
    split
    · exact rest_pos h
    · exact PosSemidef.zero
  have hs : ∑ x, ((M x)ᴴ * M x + d x) = 1 := by
    rw [sum_add_distrib]
    have ht : ∑ x, d x = rest M := by simp [d]
    rw [ht, rest, add_comm, sub_add_cancel]
  refine ⟨⟨fun x => (M x)ᴴ * M x + d x,
    fun x => (posSemidef_conjTranspose_mul_self _).add (hd x), hs⟩, fun x => ?_⟩
  change ((M x)ᴴ * M x + d x - (M x)ᴴ * M x).PosSemidef
  rw [add_sub_cancel_left]
  exact hd x

omit [DecidableEq D] [DecidableEq E] in
theorem tensor_pos {A : Matrix D D ℂ} {B : Matrix E E ℂ}
    (ha : A.PosSemidef) (hb : B.PosSemidef) : (A ⊗ₖ B).PosSemidef := by
  obtain ⟨a, rfl⟩ := posSemidef_iff_eq_transpose_mul_self.mp ha
  obtain ⟨b, rfl⟩ := posSemidef_iff_eq_transpose_mul_self.mp hb
  have he : (a ⊗ₖ b)ᴴ = aᴴ ⊗ₖ bᴴ := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp [kronecker_apply, mul_comm]
  have hp := posSemidef_conjTranspose_mul_self (a ⊗ₖ b)
  rwa [he, ← mul_kronecker_mul] at hp

omit [DecidableEq D] [DecidableEq E] in
theorem trace_nonneg (ρ : Game.State (D × E)) {A : Matrix D D ℂ} {B : Matrix E E ℂ}
    (ha : A.PosSemidef) (hb : B.PosSemidef) :
    0 ≤ (ρ.density * (A ⊗ₖ B)).trace.re := by
  obtain ⟨a, hA⟩ := posSemidef_iff_eq_transpose_mul_self.mp ρ.positive
  obtain ⟨b, hb⟩ := posSemidef_iff_eq_transpose_mul_self.mp (tensor_pos ha hb)
  have ht : (aᴴ * a * (bᴴ * b)).trace = ((a * bᴴ)ᴴ * (a * bᴴ)).trace := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc,
      trace_mul_comm _ b]
    simp only [Matrix.mul_assoc]
  rw [hA, hb, ht, ← HS.sq_trace]
  exact sq_nonneg _

omit [DecidableEq D] [DecidableEq E] in
/-- Simultaneous increases of the two positive effects can only increase
the probability of their joint occurrence. No commutation is required. -/
theorem born_mono (ρ : Game.State (D × E)) {A A' : Matrix D D ℂ} {B B' : Matrix E E ℂ}
    (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hA : (A' - A).PosSemidef) (hB : (B' - B).PosSemidef) :
    (ρ.density * (A ⊗ₖ B)).trace.re ≤ (ρ.density * (A' ⊗ₖ B')).trace.re := by
  have eA : A' = (A' - A) + A := (sub_add_cancel _ _).symm
  have eB : B' = (B' - B) + B := (sub_add_cancel _ _).symm
  have hB' : B'.PosSemidef := by rw [eB]; exact hB.add hb
  calc
    _ ≤ (ρ.density * (A ⊗ₖ B')).trace.re := by
      rw [eB, kronecker_add, Matrix.mul_add, trace_add, Complex.add_re]
      exact le_add_of_nonneg_left (trace_nonneg ρ ha hB)
    _ ≤ _ := by
      rw [eA, add_kronecker, Matrix.mul_add, trace_add, Complex.add_re]
      exact le_add_of_nonneg_left (trace_nonneg ρ hA hB')

/-- The local comparison extends to the actual accept predicate by
summing only the successful outcome pairs. -/
theorem win_le {Y : Type} [Fintype Y] (ρ : Game.State (D × E))
    (P : Game.POVM D X) (Q : Game.POVM E Y)
    {M : X → Matrix D D ℂ} {N : Y → Matrix E E ℂ}
    (hP : ∀ x, (P.effect x - (M x)ᴴ * M x).PosSemidef)
    (hQ : ∀ y, (Q.effect y - (N y)ᴴ * N y).PosSemidef) (p : X → Y → Bool) :
    (∑ x, ∑ y, if p x y then
      (ρ.density * (((M x)ᴴ * M x) ⊗ₖ ((N y)ᴴ * N y))).trace.re else 0) ≤
      Game.win ρ P Q p := by
  unfold Game.win Game.born
  apply sum_le_sum
  intro x _
  apply sum_le_sum
  intro y _
  split
  · exact born_mono ρ (posSemidef_conjTranspose_mul_self _)
      (posSemidef_conjTranspose_mul_self _) (hP x) (hQ y)
  · exact le_rfl

end LinearTest.Slack

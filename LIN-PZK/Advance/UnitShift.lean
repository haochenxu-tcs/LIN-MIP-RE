import LinearTest.HilbertSchmidt

/-! Counting and trace identities for an arbitrary ambient permutation
restricted to a component with free shifts. No invariance of the component
under the permutation is required. -/
noncomputable section
namespace LinearTest.Path
open Matrix Finset Equiv
open scoped Matrix Classical
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
variable {X Z A : Type} [Fintype X] [Fintype Z] [Fintype A]

def pointColumns (f : X → Z) : Matrix Z X ℂ :=
  Matrix.of fun z x => if z=f x then 1 else 0

def shiftCombination (s : A → X → Z) (c : A → ℂ) :=
  ∑ a, c a • pointColumns (s a)

def agreements (f g : X → Z) : ℝ :=
  ∑ x, if f x = g x then (1 : ℝ) else 0

omit [Fintype Z] in
theorem agreements_nonneg (f g : X → Z) : 0 ≤ agreements f g := by
  exact sum_nonneg fun _ _ => by split <;> norm_num

omit [Fintype Z] in
theorem agreements_self (f : X → Z) : agreements f f = Fintype.card X := by
  simp [agreements]

omit [Fintype Z] in
theorem agreements_disagreement (f g : X → Z) :
    agreements f g + ((univ.filter fun x => f x ≠ g x).card : ℝ) = Fintype.card X := by
  have h : ((univ.filter fun x => f x ≠ g x).card : ℝ) =
      ∑ x, if f x ≠ g x then (1 : ℝ) else 0 := by
    rw [← sum_filter];simp
  rw [h,agreements,← sum_add_distrib]
  calc
    _ = ∑ _ : X, (1:ℝ) := by
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : f x = g x <;> simp [hx]
    _ = _ := by simp

omit [Fintype Z] in
theorem agreements_sum (s : A → X → Z) (f : X → Z)
    (hs : ∀ x, Function.Injective (fun a => s a x)) :
    ∑ a, agreements f (s a) ≤ Fintype.card X := by
  unfold agreements
  rw [sum_comm]
  refine le_trans (b:=∑ _ : X, (1:ℝ)) ?_ (by simp)
  refine sum_le_sum fun x _ => ?_
  by_cases hh : ∃ a, f x = s a x
  · obtain ⟨a,ha⟩ := hh
    rw [sum_eq_single a,if_pos ha]
    · intro b _ hba
      exact if_neg (fun hb => hba (hs x (hb.symm.trans ha)))
    · exact fun hx => False.elim (hx (mem_univ _))
  · have h : ∀ a, f x ≠ s a x := fun a ha => hh ⟨a,ha⟩
    simp only [if_neg (h _), sum_const_zero,zero_le_one]

theorem pointColumns_trace (f g : X → Z) :
    ((pointColumns f)ᴴ * pointColumns g).trace = (agreements f g : ℂ) := by
  rw [trace,agreements,Complex.ofReal_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [diag_apply,Matrix.mul_apply,pointColumns,conjTranspose_apply,Matrix.of_apply]
  rw [sum_eq_single_of_mem (f x) (mem_univ _)]
  · by_cases h : f x=g x <;> simp [h]
  · exact fun z _ hz => by simp [hz]

omit [Fintype A] in
theorem pointColumns_orth (s : A → X → Z)
    (hs : ∀ x, Function.Injective (fun a => s a x)) (a b : A) :
    ((pointColumns (s a))ᴴ * pointColumns (s b)).trace =
      if a=b then (Fintype.card X : ℂ) else 0 := by
  rw [pointColumns_trace]
  by_cases h : a=b
  · simp [h,agreements_self]
  · have hn (x : X) : s a x ≠ s b x := fun he => h (hs x he)
    simp [agreements,h,hn]

theorem shiftCoefficient (s : A → X → Z) (f : X → Z) (c : A → ℂ) :
    ((pointColumns f)ᴴ * shiftCombination s c).trace =
      ∑ a, c a * agreements f (s a) := by
  simp only [shiftCombination,Matrix.mul_sum,Matrix.mul_smul,trace_sum,trace_smul,
    pointColumns_trace,smul_eq_mul]

theorem shiftGram (s : A → X → Z) (hs : ∀ x, Function.Injective (fun a => s a x))
    (c : A → ℂ) (a : A) :
    ((pointColumns (s a))ᴴ * shiftCombination s c).trace = c a * Fintype.card X := by
  simp only [shiftCombination,Matrix.mul_sum,Matrix.mul_smul,trace_sum,trace_smul,
    pointColumns_orth s hs,smul_eq_mul,mul_ite,mul_zero,sum_ite_eq,mem_univ,if_true]

theorem shift_sq_norm (s : A → X → Z) (hs : ∀ x, Function.Injective (fun a => s a x))
    (c : A → ℂ) :
    ‖shiftCombination s c‖^2 = ∑ a, ‖c a‖^2 * Fintype.card X := by
  rw [HS.sq_trace]
  conv_lhs => arg 1;arg 1;lhs;rw [shiftCombination]
  simp only [conjTranspose_sum,conjTranspose_smul,Matrix.sum_mul,Matrix.smul_mul,
    trace_sum,trace_smul,smul_eq_mul,shiftGram s hs,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_assoc,Complex.star_def,mul_comm _ (c i),Complex.mul_conj,Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_natCast,← Complex.ofReal_mul,Complex.ofReal_re]

end LinearTest.Path

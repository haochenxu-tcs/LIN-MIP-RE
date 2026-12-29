import Recovery.AlgebraCoverage
import LinearTest.InternalChannel

/-! # Uniform estimates for the tail of a resolvent family -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset
open scoped Matrix ComplexOrder BigOperators
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {n J : Type} [Fintype n] [DecidableEq n] [Fintype J] [Nonempty J]
  {g : ℝ} {f : ℕ → Matrix n n ℂ} {k : ℕ}

def stack (f : ℕ → Matrix n n ℂ) (k : ℕ) := ∑ i ∈ range k, f i

theorem stack_pos (hf : ∀ i < k, (f i).PosSemidef) : (stack f k).PosSemidef := by
  unfold stack
  induction k with
  | zero => rw [sum_range_zero];exact PosSemidef.zero
  | succ k ih =>
    rw [sum_range_succ]
    exact (ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))).add (hf k (Nat.lt_succ_self _))

theorem stack_proj (hf : ∀ i < k, Projection (f i)) : (stack f k).PosSemidef :=
  stack_pos fun i hi => (hf i hi).pos

def boundary (v : J → unitaryGroup n ℂ) (X : Matrix n n ℂ) :=
  Cheeger.energy (lazyMatrix v) X

theorem boundary_pos (v : J → unitaryGroup n ℂ) (X : Matrix n n ℂ) : 0 ≤ boundary v X := by
  rw [boundary,lazy_energy_matrix,expect_eq_sum_div_card]
  exact div_nonneg (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
    (by positivity)

theorem piece_energy {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hf : ∀ i < k, Projection (f i))
    (v : J → unitaryGroup n ℂ) :
    r^5 * ∑ i ∈ range k, boundary v (piece r f i) ≤
      13060 * ∑ i ∈ range k, boundary v (f i) := by
  simp only [boundary,lazy_energy_matrix,expect_eq_sum_div_card,← Finset.sum_div,
    ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [sum_comm,sum_comm (s:=range k),Finset.mul_sum,Finset.mul_sum]
  exact sum_le_sum fun j _ => piece_boundary hr hr' hf (v j).val

def tail (g : ℝ) (f : ℕ → Matrix n n ℂ) (i : ℕ) := piece (g^2) f (i+1)

theorem tail_energy (hg : 0 < g) (hg' : g ≤ 1)
    (hf : ∀ i < k+1, Projection (f i)) (v : J → unitaryGroup n ℂ)
    (he : (∑ i ∈ range (k+1), boundary v (f i)) ≤ g^16 * Fintype.card n) :
    (∑ i ∈ range k, boundary v (tail g f i)) ≤ 13060 * g^6 * Fintype.card n := by
  have h := (piece_energy (by positivity : 0 < g^2) (pow_le_one₀ (n:=2) hg.le hg') hf v).trans
    (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 13060))
  rw [sum_range_succ'] at h
  unfold tail
  apply (mul_le_mul_iff_of_pos_left (by positivity : 0 < (g^2)^5)).mp
  linarith only [h,mul_nonneg (by positivity : 0 ≤ (g^2)^5)
    (boundary_pos v (piece (g^2) f 0))]

theorem tail_total (hg : 0 < g) (hf : ∀ i < k+1, Projection (f i)) :
    (1 - stack (tail g f) k).PosSemidef ∧
      (1 - stack (tail g f) k).trace.re ≤
        (f 0).trace.re + lowCount (stack_proj hf) g + g * Fintype.card n := by
  let r := g^2
  let A := r • (1:Matrix n n ℂ)
  let B := A + f 0
  let C := A + stack f (k+1)
  have hr : 0 < r := by unfold r;positivity
  have h0 := hf 0 (Nat.succ_pos k)
  have ha : Lower r A := Lower.initial hr
  have hb : Lower r B := by simpa [B] using ha.update h0 zero_le_one
  have hc : Lower r C := ⟨hr,by simpa [C,A] using stack_proj hf⟩
  have he : stack (tail g f) k = r • B⁻¹ - r • C⁻¹ := by
    have h := piece_sum r f (k+1)
    rw [sum_range_succ'] at h
    have h1 : resolventArg r f 0 = A := by simp [resolventArg,A]
    have h2 : resolventArg r f (0+1) = B := by rw [resolventArg_succ,h1]
    change ∑ i ∈ range k, piece r f (i+1) = r • B⁻¹ - r • C⁻¹
    rw [show piece r f 0 = r • A⁻¹ - r • B⁻¹ by
      rw [piece,increment,h1,h2,smul_sub],h1] at h
    exact add_right_cancel
      (h.trans (show r • A⁻¹ - r • C⁻¹ = r • B⁻¹ - r • C⁻¹ + (r • A⁻¹ - r • B⁻¹) by abel))
  have hv : 1-r • B⁻¹ = f 0 * B⁻¹ := by
    have hl := hb.right
    change (r•1+f 0)*B⁻¹=1 at hl
    rw [Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul] at hl
    exact sub_eq_of_eq_add' hl.symm
  rw [he,sub_sub_eq_add_sub,add_sub_right_comm]
  refine ⟨(hb.upper le_rfl).add (scale_pos hr.le hc.invpos),?_⟩
  rw [hv,trace_add,Complex.add_re,add_assoc]
  exact add_le_add (ha.overlap_le hb rfl h0) (last_trace (stack_proj hf) hg)

theorem tail_trace (hf : ∀ i < k+1, Projection (f i))
    (hs : (stack f (k+1)).trace.re ≤ 3 * Fintype.card n) :
    (∑ i ∈ range k, (f (i+1)).trace.re) ≤ 3 * Fintype.card n := by
  rw [stack,sum_range_succ',trace_add,Complex.add_re,trace_sum,Complex.re_sum] at hs
  exact (le_add_of_nonneg_right (hf 0 (Nat.succ_pos k)).tr_nonneg).trans hs

end LinearTest.Internal.Improvement

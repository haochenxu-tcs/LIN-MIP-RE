import Recovery.AlgebraPotential

/-! # The triangular resolvent bound

A discrete proof of Lemma 3.2 of Alekseev–Liu–Thom. The absolute constant
is 1632. Both off-diagonal directions are bounded, and u may be arbitrary.
All sums below use unnormalized Frobenius squares. Dividing both sides
by the dimension gives the normalized statement without changing the constant.
-/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset
open scoped Matrix
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {n : Type} [Fintype n] [DecidableEq n] {A B F : Matrix n n ℂ} {r s : ℝ}

theorem mesh_exists (hr : 0 < r) (hr' : r ≤ 1) :
    ∃ (s : ℝ) (m : ℕ), 0 ≤ s ∧ 2*s ≤ r ∧ r ≤ 3*s ∧ ((m:ℝ)+1)*s=1 := by
  let m := ⌈2/r⌉₊
  have hm : 2/r ≤ (m:ℝ) := Nat.le_ceil _
  have hm' : (m:ℝ) < 2/r + 1 := Nat.ceil_lt_add_one (by positivity)
  have hmn : m ≠ 0 := by
    intro h
    rw [h,Nat.cast_zero] at hm
    exact not_le.mpr (by positivity) hm
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hmn
  rw [hk,Nat.cast_succ] at hm hm'
  have hp : 0 < (k:ℝ)+1 := by positivity
  refine ⟨1/((k:ℝ)+1),k,by positivity,?_,?_,mul_div_cancel₀ _ hp.ne'⟩
  · rw [← mul_div_assoc,mul_one,div_le_iff₀ hp,mul_comm r]
    exact (div_le_iff₀ hr).mp hm
  · rw [← mul_div_assoc,mul_one,le_div_iff₀ hp]
    have h := (lt_div_iff₀ hr).mp (show (k:ℝ)+1-1 < 2/r by linarith only [hm'])
    linarith only [h,hr']

private theorem Lower.walk (ha : Lower r A) (hf : Projection F)
    (hs : 0 ≤ s) (hsmall : 2*s ≤ r) (u : Matrix n n ℂ) (k : ℕ) :
    r * potential u (A + ((k:ℝ)*s) • F) ≤
      r * potential u A + 34*((k:ℝ)*s) * ‖bracket u F‖^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ht := ha.update hf (mul_nonneg (Nat.cast_nonneg k) hs)
    have h := ht.step (ht.update hf hs) rfl hf hs hsmall u
    rw [Nat.cast_succ,add_mul,one_mul,add_smul,← add_assoc]
    have hn := mul_nonneg (by positivity : 0 ≤ s*r^2/16)
      (cutSq_pos F (bracket u (A + ((k:ℝ)*s) • F)⁻¹))
    linarith only [ih,h,hn]

theorem Lower.advance (ha : Lower r A) (hr : r ≤ 1) (hf : Projection F)
    (u : Matrix n n ℂ) :
    r * potential u (A+F) + r^3/48 * cutSq F (bracket u A⁻¹) ≤
      r * potential u A + 34 * ‖bracket u F‖^2 := by
  obtain ⟨s,k,hs,hs',hs'',hk⟩ := mesh_exists ha.positive hr
  have ht := ha.update hf hs
  have h1 := ha.step ht rfl hf hs hs' u
  have h2 := ht.walk hf hs hs' u k
  have hk' : s+(k:ℝ)*s=1 := by linarith only [hk]
  rw [add_assoc,← add_smul,hk',one_smul] at h2
  have h3 := mul_le_mul_of_nonneg_right hs''
    (mul_nonneg (sq_nonneg r) (cutSq_pos F (bracket u A⁻¹)))
  linarith only [h1,h2,h3,congrArg (fun t => t * ‖bracket u F‖^2) hk']

def resolventArg (r : ℝ) (f : ℕ → Matrix n n ℂ) (k : ℕ) :=
  r • (1 : Matrix n n ℂ) + ∑ i ∈ range k, f i

omit [Fintype n] in
theorem resolventArg_succ (r : ℝ) (f : ℕ → Matrix n n ℂ) (k : ℕ) :
    resolventArg r f (k+1) = resolventArg r f k + f k := by
  rw [resolventArg,resolventArg,sum_range_succ,add_assoc]

theorem resolvent_partial (hr : 0 < r) (hr' : r ≤ 1)
    (f : ℕ → Matrix n n ℂ) (u : Matrix n n ℂ)
    (k : ℕ) (hf : ∀ i < k, Projection (f i)) :
    Lower r (resolventArg r f k) ∧
    r * potential u (resolventArg r f k) +
      r^3/48 * (∑ i ∈ range k, cutSq (f i) (bracket u (resolventArg r f i)⁻¹)) ≤
      34 * ∑ i ∈ range k, ‖bracket u (f i)‖^2 := by
  induction k with
  | zero =>
    have ht : bracket u (r • (1 : Matrix n n ℂ)) = 0 := by
      rw [bracket,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul,sub_self]
    refine ⟨by simpa [resolventArg] using (Lower.initial (n:=n) hr),?_⟩
    simp [resolventArg,potential,ht,quad]
  | succ k ih =>
    obtain ⟨ha,he⟩ := ih fun i hi => hf i (Nat.lt_succ_of_lt hi)
    have hk := hf k (Nat.lt_succ_self k)
    rw [resolventArg_succ,sum_range_succ,sum_range_succ]
    exact ⟨by simpa using ha.update hk zero_le_one,
      by linarith only [he,ha.advance hr' hk u]⟩

theorem resolvent_estimate (hr : 0 < r) (hr' : r ≤ 1)
    (f : ℕ → Matrix n n ℂ) (u : Matrix n n ℂ)
    (k : ℕ) (hf : ∀ i < k, Projection (f i)) :
    (∑ i ∈ range k, ‖bracket u (resolventArg r f i)⁻¹ * f i‖^2) ≤
      (1632 / r^3) * ∑ i ∈ range k, ‖bracket u (f i)‖^2 := by
  obtain ⟨ha,h⟩ := resolvent_partial hr hr' f u k hf
  have hc : (∑ i ∈ range k, ‖bracket u (resolventArg r f i)⁻¹ * f i‖^2) ≤
      ∑ i ∈ range k, cutSq (f i) (bracket u (resolventArg r f i)⁻¹) :=
    sum_le_sum fun _ _ => le_add_of_nonneg_right (sq_nonneg _)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [h,mul_nonneg hr.le (ha.potential_pos u),
    mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ r^3)]

end LinearTest.Internal.Improvement

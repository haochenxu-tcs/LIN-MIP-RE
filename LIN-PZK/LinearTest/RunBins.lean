import LinearTest.ArithmeticSequence

/-! # Integer implementations of the arithmetic bins of P B.2
All computations before the interpretation map use integers, including
the carry with half-integer ties rounded upward. The two alphabets contain
2^50 and 2^50+1 symbols respectively.
-/
namespace LinearTest.Run
open Coefficient (Near delta)
open Product (Phase)

def base : ℤ := 1125899906842624
abbrev CircleBin := Fin 1125899906842624
abbrev LiftBin := Fin 1125899906842625
def circ (b : CircleBin) : ℤ := b.val
def lift (b : LiftBin) : ℤ := (b.val : ℤ) - 562949953421312
def nint (x : ℤ) := (x + 562949953421312) / base
def residue (x : ℤ) := x - nint x * base
def approx (x : ℤ) : Bool := decide (|residue x| ≤ 10)
def twist (x : ℤ) : Bool := decide (|residue x| ≤ 50)
def angle (k x : ℤ) : Bool := decide (k * |residue x| ≤ base)
def pin (x : ℤ) : Bool := decide (residue (1024*x) = 0)
def small (x : ℤ) : Bool := decide (220 * |x| ≤ base)
def unit (x : ℤ) : Bool := decide (base ≤ 1500*x ∧ 700*x ≤ base)

noncomputable section
def real (x : ℤ) : ℝ := x / (base : ℝ)

theorem base_pos : 0 < (base : ℝ) := by norm_num [base]

theorem delta_eq : delta = 1 / (base : ℝ) := by norm_num [delta,Coefficient.mesh,base]

theorem real_add (x y : ℤ) : real (x+y) = real x + real y := by
  simp only [real,Int.cast_add,add_div]

theorem real_sub (x y : ℤ) : real (x-y) = real x - real y := by
  simp only [real,Int.cast_sub,sub_div]

theorem real_mul (k x : ℤ) : real (k*x) = (k : ℝ) * real x := by
  simp only [real,Int.cast_mul,mul_div_assoc]

theorem real_residue (x : ℤ) : real (residue x) = real x - (nint x : ℝ) := by
  rw [residue,real_sub,real_mul,show real base = 1 from div_self base_pos.ne',mul_one]

theorem residual_bound (x : ℤ) : 2 * |residue x| ≤ base := by
  unfold residue nint base
  rw [abs_eq_max_neg]
  omega

theorem nearest (x : ℤ) : Carry.Rounded (real x) (nint x) := by
  unfold Carry.Rounded
  rw [← real_residue,real,abs_div,abs_of_pos base_pos,div_le_div_iff₀ base_pos (by norm_num)]
  rw [one_mul,mul_comm]
  exact_mod_cast residual_bound x

theorem lift_bound (x : LiftBin) : |real (lift x)| ≤ 1/2 := by
  rw [real,abs_div,abs_of_pos base_pos,div_le_div_iff₀ base_pos (by norm_num),one_mul]
  have he : |lift x| * 2 ≤ base := by
    unfold lift base
    rw [abs_eq_max_neg]
    omega
  exact_mod_cast he

theorem pin_ok {x : ℤ} (h : pin x) : ((1024 * real x : ℝ) : Phase) = 0 := by
  have he : residue (1024*x) = 0 := of_decide_eq_true h
  have hf := real_residue (1024*x)
  rw [he,real_mul,show real 0 = 0 by simp [real]] at hf
  push_cast at hf
  apply (AddCircle.coe_eq_zero_iff (1:ℝ)).mpr
  refine ⟨nint (1024*x),?_⟩
  rw [zsmul_eq_mul,mul_one]
  exact (sub_eq_zero.mp hf.symm).symm

theorem approx_ok {x : ℤ} (h : approx x) : Near (10 * delta) (real x) := by
  refine ⟨nint x,?_⟩
  rw [← real_residue,real,abs_div,abs_of_pos base_pos,delta_eq,← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast (of_decide_eq_true h : |residue x| ≤ 10)) base_pos.le

theorem twist_ok {x : ℤ} (h : twist x) : Near (50 * delta) (real x) := by
  refine ⟨nint x,?_⟩
  rw [← real_residue,real,abs_div,abs_of_pos base_pos,delta_eq,← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast (of_decide_eq_true h : |residue x| ≤ 50)) base_pos.le

theorem angle_ok {k x : ℤ} (hk : 0 < k) (h : angle k x) : Near (1 / (k:ℝ)) (real x) := by
  refine ⟨nint x,?_⟩
  rw [← real_residue,real,abs_div,abs_of_pos base_pos,
    div_le_div_iff₀ base_pos (Int.cast_pos.mpr hk),one_mul,mul_comm]
  exact_mod_cast (of_decide_eq_true h : k * |residue x| ≤ base)

theorem small_ok {x : ℤ} (h : small x) : |real x| ≤ 1/220 := by
  rw [real,abs_div,abs_of_pos base_pos,div_le_div_iff₀ base_pos (by norm_num),one_mul,mul_comm]
  exact_mod_cast (of_decide_eq_true h : 220 * |x| ≤ base)

theorem unit_ok {x : ℤ} (h : unit x) : 1/1500 ≤ real x ∧ real x ≤ 1/700 := by
  have he : base ≤ 1500*x ∧ 700*x ≤ base := of_decide_eq_true h
  rw [real,div_le_div_iff₀ (by norm_num) base_pos,div_le_div_iff₀ base_pos (by norm_num),
    one_mul,mul_comm (x:ℝ),mul_comm (x:ℝ)]
  exact_mod_cast he

end
end LinearTest.Run

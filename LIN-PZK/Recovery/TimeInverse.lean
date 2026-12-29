import Recovery.TimeArithmetic

/-! # Lifting an inverse of an odd word in a fixed number of rounds -/
namespace LinearTest.Time.Program
variable {m : ℕ} {A : Type} [Finite A]

abbrev InvState := Bool × Bool
def arg : Program InvState Bool := .table (·.1)
def guess : Program InvState Bool := .table (·.2)
def invStep : Program InvState InvState :=
  arg.both (guess.times ((unitWord.plus unitWord).plus (arg.times guess).minus))

def inverse (p : Program A Bool) :=
  ((p.both unitWord).seq (.loop invStep)).seq guess

theorem arg_step (x : Bus InvState m) : arg.run (invStep.eval m x) = arg.run x := by
  rfl

theorem inv_step (x : Bus InvState m) :
    1 - arg.run (invStep.eval m x) * guess.run (invStep.eval m x) =
      (1 - arg.run x * guess.run x)^2 := by
  rw [arg_step]
  change 1 - arg.run x *
    (guess.times ((unitWord.plus unitWord).plus (arg.times guess).minus)).run x = _
  rw [run_times,run_plus,run_plus,run_minus,run_times,run_unit]
  ring

/-- Initially the error is even. At each round the error squares.
We keep just one more guaranteed zero bit per round. -/
theorem lifting (x : Bus InvState m) (hx : ∃ t, 1 - arg.run x * guess.run x = 2*t) (k : ℕ) :
    let y := steps (invStep.eval m) k x
    arg.run y = arg.run x ∧
      ∃ t, 1 - arg.run y * guess.run y = (2 : R m)^k * 2*t := by
  induction k with
  | zero =>
    simp only [steps,pow_zero,one_mul]
    exact ⟨trivial,hx⟩
  | succ k ih =>
    dsimp only at *
    obtain ⟨ha,t,ht⟩ := ih
    refine ⟨(arg_step _).trans ha, (2:R m)^k*t^2, ?_⟩
    rw [steps, inv_step, ht,pow_succ]
    ring

theorem lifted (x : Bus InvState m) (hx : ∃ t, 1 - arg.run x * guess.run x = 2*t) :
    arg.run x * guess.run (steps (invStep.eval m) m x) = 1 := by
  obtain ⟨ha,t,ht⟩ := lifting x hx m
  rw [ha,width_zero,zero_mul,zero_mul,sub_eq_zero] at ht
  exact ht.symm

theorem run_inverse (p : Program A Bool) (x : Bus A m) (hp : low (p.eval m x) = true) :
    p.run x * p.inverse.run x = 1 := by
  apply lifted ((p.both unitWord).eval m x)
  change ∃ t, 1 - p.run x * run unitWord x = 2*t
  refine ⟨-num (shift false (p.eval m x)),?_⟩
  rw [run_unit,mul_one,run,num_shift (p.eval m x),hp,Bool.toNat_true,Nat.cast_one]
  ring

end LinearTest.Time.Program

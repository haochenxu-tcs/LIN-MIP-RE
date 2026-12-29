import Recovery.TimeArithmetic

/-! # Computing external wrap bits and the three high fractional bits

Three modular doublings with the overflow flags retained give the
first three binary digits of the fraction x/2^m, even at width 1 or 2.
-/
namespace LinearTest.Time
variable {m : ℕ}

def overflow (x y : Digits m) := carry false x y
def dbl (x : Digits m) := ripple false x x

theorem add_flag (x y : Digits m) :
    read x + read y = read (ripple false x y) + 2^m * (overflow x y).toNat := by
  simpa only [overflow,Bool.toNat_false,Nat.add_zero] using ripple_spec false x y

theorem overflow_iff (x y : Digits m) :
    overflow x y = true ↔ 2^m ≤ (num x).val + (num y).val := by
  rw [num_val,num_val]
  have h := add_flag x y
  have g := read_lt (ripple false x y)
  cases e : overflow x y <;> rw [e] at h <;>
    simp only [Bool.toNat_true,Bool.toNat_false,mul_zero,mul_one] at h <;>
    simp <;> omega

def high (b : Bool × Bool × Bool) : Fin 8 :=
  ⟨4*b.1.toNat + 2*b.2.1.toNat + b.2.2.toNat, by
    rcases b with ⟨a,b,c⟩
    cases a <;> cases b <;> cases c <;> decide⟩

def top (x : Digits m) := high (overflow x x, overflow (dbl x) (dbl x),
  overflow (dbl (dbl x)) (dbl (dbl x)))

theorem dbl_spec (x : Digits m) :
    read x + read x = read (dbl x) + 2^m * (overflow x x).toNat :=
  add_flag x x

theorem top_spec (x : Digits m) :
    8*read x = read (dbl (dbl (dbl x))) + 2^m * (top x).val := by
  have a := dbl_spec x
  have b := dbl_spec (dbl x)
  have c := dbl_spec (dbl (dbl x))
  simp only [top,high,Nat.mul_add,show ∀ d, 2^m * (4*d) = 4*(2^m*d)
    from fun d => Nat.mul_left_comm _ _ _,show ∀ d, 2^m * (2*d) = 2*(2^m*d)
    from fun d => Nat.mul_left_comm _ _ _]
  omega

theorem top_bounds (x : Digits m) :
    2^m * (top x).val ≤ 8*(num x).val ∧ 8*(num x).val < 2^m * ((top x).val+1) := by
  have := read_lt (dbl (dbl (dbl x)))
  rw [num_val,top_spec,Nat.mul_succ]
  omega

namespace Program
variable {A : Type} [Finite A]

def wrapped (p q : Program A Bool) :=
  (p.both q).seq (.report false fun c b => (adder c b).1)

omit [Finite A] in
theorem eval_wrapped (p q : Program A Bool) (x : Bus A m) :
    (p.wrapped q).eval m x = fun _ => overflow (p.eval m x) (q.eval m x) := by
  rfl

def coarse (p : Program A Bool) : Program A (Fin 8) :=
  let q := p.plus p
  let r := q.plus q
  ((p.wrapped p).both ((q.wrapped q).both (r.wrapped r))).seq (.table high)

omit [Finite A] in
theorem eval_coarse (p : Program A Bool) (x : Bus A m) :
    p.coarse.eval m x = fun _ => top (p.eval m x) := by
  rfl

end Program
end LinearTest.Time

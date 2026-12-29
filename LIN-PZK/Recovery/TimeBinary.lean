import Recovery.TimeEager

/-! # Bit-by-bit unsigned words, carry propagation and shifts -/
namespace LinearTest.Time

abbrev Digits := Bus Bool

def read : ∀ {m : ℕ}, Digits m → ℕ
  | 0, _ => 0
  | _+1, x => (x 0).toNat + 2 * read (drop x)

variable {m : ℕ}

theorem read_next (x : Digits (m+1)) : read x = (x 0).toNat + 2*read (drop x) := by rw [read]

theorem read_lt (x : Digits m) : read x < 2^m := by
  induction m with
  | zero => rw [read]; decide
  | succ n ih =>
    have := ih (drop x)
    rw [read, Nat.pow_succ']
    cases x 0 <;> simp only [Bool.toNat_true, Bool.toNat_false] <;> omega

theorem read_bit (x : Digits m) (i : Fin m) : (read x).testBit i.val = x i := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [read, Fin.val_zero, Nat.testBit_zero]
      cases x 0 <;> simp
    · rw [read, Fin.val_succ, Nat.testBit_succ]
      have h : ((x 0).toNat + 2 * read (drop x)) / 2 = read (drop x) := by
        cases x 0 <;> simp only [Bool.toNat_true, Bool.toNat_false] <;> omega
      rw [h]
      exact ih (drop x) j

theorem read_zero (m : ℕ) : read (fun _ : Fin m => false) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [read,show drop (fun _ : Fin (m+1) => false) = (fun _ => false) from rfl,ih]
    rfl

theorem complement (x : Digits m) :
    read (fun i => !x i) + read x + 1 = 2^m := by
  induction m with
  | zero => rfl
  | succ n ih =>
    have h := ih (drop x)
    rw [read,read_next x,Nat.pow_succ']
    change (!x 0).toNat + 2*read (fun i => !(drop x i)) +
      ((x 0).toNat + 2*read (drop x)) + 1 = _
    cases x 0 <;> simp only [Bool.not_true,Bool.not_false,Bool.toNat_false,Bool.toNat_true] <;> omega

theorem read_shift (x : Digits m) : read (shift false x) = read x / 2 := by
  induction m with
  | zero => simp [read]
  | succ n ih =>
    have h : shift false x = Fin.cases (if h : 1 < n+1 then x ⟨1,h⟩ else false)
        (shift false (drop x)) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · rw [Fin.cases_succ]
        simp only [shift, Fin.val_succ, Nat.succ_lt_succ_iff,drop]
        rfl
    cases n with
    | zero =>
      rw [h,read,read_next x]
      simp only [Fin.cases_zero, Nat.lt_irrefl, dite_false, Bool.toNat_false, read]
      cases x 0 <;> rfl
    | succ n =>
      rw [read,read_next x]
      have h₀ : shift false x 0 = drop x 0 := by
        simp only [shift, Fin.val_zero, Nat.zero_add, dif_pos (show 1<n+2 by omega)]
        rfl
      have hd : drop (shift false x) = shift false (drop x) := by
        rw [h];funext i;exact Fin.cases_succ i
      rw [h₀,hd,ih,read_next (drop x)]
      cases x 0 <;> cases drop x 0 <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

def adder (c : Bool) (b : Bool × Bool) : Bool × Bool :=
  ((b.1 && b.2) || ((b.1 ^^ b.2) && c), (b.1 ^^ b.2) ^^ c)

theorem adder_spec (c : Bool) (b : Bool × Bool) :
    b.1.toNat + b.2.toNat + c.toNat =
      (adder c b).2.toNat + 2*(adder c b).1.toNat := by
  rcases b with ⟨b,d⟩
  cases b <;> cases d <;> cases c <;> rfl

def ripple (c : Bool) (x y : Digits m) :=
  scan adder m c (fun i => (x i,y i))
def carry (c : Bool) (x y : Digits m) :=
  fold (fun t b => (adder t b).1) m c (fun i => (x i,y i))

theorem ripple_spec (c : Bool) (x y : Digits m) :
    read x + read y + c.toNat =
      read (ripple c x y) + 2^m * (carry c x y).toNat := by
  induction m generalizing c with
  | zero => simp [read,carry,fold]
  | succ n ih =>
    let p := adder c (x 0,y 0)
    have h : (x 0).toNat + (y 0).toNat + c.toNat = p.2.toNat + 2*p.1.toNat :=
      adder_spec c (x 0,y 0)
    have t := ih p.1 (drop x) (drop y)
    have hh : ripple c x y 0 = p.2 := by rfl
    have hd : drop (ripple c x y) = ripple p.1 (drop x) (drop y) := by
      funext i
      rfl
    have hc : carry c x y = carry p.1 (drop x) (drop y) := by
      rw [carry,fold]
      rfl
    rw [read,read_next y,read_next (ripple c x y),
      hh,hd,hc,Nat.pow_succ',Nat.mul_assoc]
    omega

def low (x : Digits m) := if h : 0 < m then x ⟨0,h⟩ else false

theorem low_value (x : Digits m) : (low x).toNat = read x % 2 := by
  cases m with
  | zero => rfl
  | succ n =>
    rw [read,low,dif_pos (Nat.zero_lt_succ n)]
    change (x 0).toNat = _
    cases x 0 <;> simp

def latch (s : Option Bool) (b : Bool) : Option Bool × Bool :=
  (some (s.getD b),s.getD b)

theorem latch_set (b : Bool) (x : Digits m) :
    scan latch m (some b) x = fun _ => b := by
  induction m with
  | zero => funext i;exact Fin.elim0 i
  | succ n ih =>
    funext i
    rw [scan]
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact congrFun (ih (drop x)) j

theorem latch_spec (x : Digits m) :
    scan latch m none x = fun _ => low x := by
  cases m with
  | zero => funext i;exact Fin.elim0 i
  | succ n =>
    funext i
    rw [scan,low,dif_pos (Nat.zero_lt_succ n)]
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact congrFun (latch_set (x 0) (drop x)) j

end LinearTest.Time

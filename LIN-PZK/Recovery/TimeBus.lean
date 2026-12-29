import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Finite.Prod

/-! # Fixed programs of synchronous finite-state scans

At width m a symbol in each of the m columns is drawn from a fixed finite
alphabet. A scan passes once from low to high, with a fixed finite control.
An aggregate additionally broadcasts the final state in a return pass.
A one-place shift reads the next column (or the indicated boundary symbol).
The only loop visits m columns of a unary clock. Branches in parallel use
independent buffers. A single program is required for every width.
-/
namespace LinearTest.Time

abbrev Bus (A : Type) (m : ℕ) := Fin m → A

def drop {A : Type} {n : ℕ} (x : Bus A (n+1)) : Bus A n := fun i => x i.succ

def scan {A B S : Type} (f : S → A → S × B) :
    ∀ m : ℕ, S → Bus A m → Bus B m
  | 0, _, _ => Fin.elim0
  | m+1, s, x =>
    let t := f s (x 0)
    Fin.cases t.2 (scan f m t.1 (drop x))

def fold {A S : Type} (f : S → A → S) :
    ∀ m : ℕ, S → Bus A m → S
  | 0, s, _ => s
  | m+1, s, x => fold f m (f s (x 0)) (drop x)

def shift {A : Type} (a : A) {m : ℕ} (x : Bus A m) : Bus A m :=
  fun i => if h : i.val + 1 < m then x ⟨i.val+1,h⟩ else a

def steps {A : Type} (f : A → A) : ℕ → A → A
  | 0, x => x
  | n+1, x => f (steps f n x)

inductive Program : Type → Type → Type 1
  | table {A B : Type} [Finite A] [Finite B] (f : A → B) : Program A B
  | scanL {A B S : Type} [Finite A] [Finite B] [Finite S] (s : S)
      (f : S → A → S × B) : Program A B
  | report {A S : Type} [Finite A] [Finite S] (s : S) (f : S → A → S) : Program A S
  | next {A : Type} [Finite A] (pad : A) : Program A A
  | seq {A B C : Type} (p : Program A B) (q : Program B C) : Program A C
  | both {A B C : Type} (p : Program A B) (q : Program A C) : Program A (B × C)
  | loop {A : Type} (p : Program A A) : Program A A

namespace Program
variable {A B C : Type}

def eval {A B : Type} : Program A B → ∀ m, Bus A m → Bus B m
  | @Program.table _ _ _ _ f, _, x => fun i => f (x i)
  | @Program.scanL _ _ _ _ _ _ s f, m, x => scan f m s x
  | @Program.report _ _ _ _ s f, m, x => fun _ => fold f m s x
  | @Program.next _ _ b, _, x => shift b x
  | .seq p q, m, x => q.eval m (p.eval m x)
  | .both p q, m, x => fun i => (p.eval m x i,q.eval m x i)
  | .loop p, m, x => steps (p.eval m) m x

/-- A sweep and rewind, including detecting the boundary and setting up
the finite control. A tape of a fixed product alphabet is one tape. -/
def pass (m : ℕ) := 2*(m+1)

/-- Pairing pays for duplicating input and joining outputs, in addition
to both computations. A loop pays to set up a unary clock and to maintain
it during each round. No operation on a width-m integer is a primitive. -/
def time {A B : Type} : Program A B → ℕ → ℕ
  | @Program.table _ _ _ _ _, m => pass m
  | @Program.scanL _ _ _ _ _ _ _ _, m => pass m
  | @Program.report _ _ _ _ _ _, m => 2*pass m
  | @Program.next _ _ _, m => 2*pass m
  | .seq p q, m => p.time m + q.time m
  | .both p q, m => p.time m + q.time m + 2*pass m
  | .loop p, m => pass m + m*(p.time m + pass m)

def degree {A B : Type} : Program A B → ℕ
  | @Program.table _ _ _ _ _ | @Program.scanL _ _ _ _ _ _ _ _ | @Program.report _ _ _ _ _ _ | @Program.next _ _ _ => 1
  | .seq p q | .both p q => max p.degree q.degree
  | .loop p => p.degree + 1

def coeff {A B : Type} : Program A B → ℕ
  | @Program.table _ _ _ _ _ | @Program.scanL _ _ _ _ _ _ _ _ | @Program.report _ _ _ _ _ _ | @Program.next _ _ _ => 4
  | .seq p q | .both p q => p.coeff + q.coeff + 4
  | .loop p => p.coeff + 4

theorem positive (p : Program A B) : 0 < p.degree := by
  induction p <;> simp only [degree] <;> omega

private theorem enlarge {n a j k z : ℕ} (h : a ≤ z * (n+1)^j) (hj : j ≤ k) :
    a ≤ z * (n+1)^k :=
  Nat.le_trans h (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hj))

private theorem catTime {n a b i j s t : ℕ} (hi : 0 < i)
    (ha : a ≤ s * (n+1)^i) (hb : b ≤ t * (n+1)^j) :
    a + b + 2*pass n ≤ (s+t+4)*(n+1)^max i j := by
  have hu := enlarge ha (Nat.le_max_left i j)
  have hv := enlarge hb (Nat.le_max_right i j)
  have hw := Nat.pow_le_pow_right (n:=n+1) (show n+1>0 by omega)
    (show 1 ≤ max i j by omega)
  rw [Nat.pow_one] at hw
  rw [Nat.add_mul,Nat.add_mul]
  unfold pass
  omega

/-- A syntax-dependent polynomial, valid on every input and at every width. -/
theorem polynomial (p : Program A B) (n : ℕ) :
    p.time n ≤ p.coeff * (n+1)^p.degree := by
  induction p with
  | seq p q ih jh =>
    simp only [time,coeff,degree]
    exact Nat.le_trans (Nat.le_add_right _ _) (catTime p.positive ih jh)
  | both p q ih jh =>
    simp only [time,coeff,degree]
    exact catTime p.positive ih jh
  | loop p ih =>
    simp only [time,coeff,degree]
    have hw := Nat.pow_le_pow_right (n:=n+1) (show n+1>0 by omega)
      (show 1 ≤ p.degree from p.positive)
    rw [Nat.pow_one] at hw
    have hv : p.time n + pass n ≤ (p.coeff+4)*(n+1)^p.degree := by
      rw [Nat.add_mul]; unfold pass; omega
    have hk := Nat.mul_le_mul_left n hv
    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_succ,
      Nat.mul_comm ((p.coeff+4)*(n+1)^p.degree) n]
    have hl : pass n ≤ (p.coeff+4)*(n+1)^p.degree := by
      rw [Nat.add_mul]; unfold pass; omega
    omega
  | _ => simp only [time,coeff,degree,Nat.pow_one,pass]; omega

end Program
end LinearTest.Time

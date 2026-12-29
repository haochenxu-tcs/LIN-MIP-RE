import Complexity

/-!
# Composition of the source stack clocks with the bit evaluator

The finite program consists of four fixed clocked stack machines and a
table indexed by the width, one bit, and an eight-bit integer. The numerical
values in the specifications below denote the binary words at the interfaces.
The cost includes the original stack clocks, copying the input and the
source fields, removing high zeros, and evaluation of all five expressions.
-/

noncomputable section
namespace PZK.Binary
open LinearTest LinearTest.Game

/-- Strip high zero bits in one return pass. -/
def trim : B → B
  | [] => []
  | a :: t => match trim t with
    | [] => if a then [true] else []
    | b :: w => a :: b :: w

theorem trim_eq (x : B) : trim x = (val x).bits := by
  induction x with
  | nil => simp [trim,val]
  | cons a t ih =>
    have hv : val (a::t) = Nat.bit a (val t) := by cases a <;> simp [val,Nat.bit]; omega
    rw [trim,ih,hv]
    cases e : val t with
    | zero => cases a <;> simp [Nat.bit]
    | succ n =>
      rw [Nat.bits_append_bit _ _ (by simp)]
      cases he : (n+1).bits with
      | nil =>
        have h := val_bits (n+1)
        rw [he,val] at h
        omega
      | cons => rfl

def digits (w : List ℕ) : B := w.map (fun i => decide (i % 2 = 1))

theorem digits_val (w : List ℕ) : val (digits w) = stackNumber w := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    change (decide (a%2 = 1)).toNat + 2 * val (digits t) = a%2 + 2 * stackNumber t
    rw [ih]
    by_cases h : a%2 = 1 <;> simp [h]
    omega

theorem emitted (w : List ℕ) : trim (digits w) = (stackNumber w).bits := by
  rw [trim_eq,digits_val]

structure Clock where
  machine : PolyStack.Machine
  C : ℕ
  D : ℕ

def Clock.fuel (m : Clock) := PolyStack.budget m.C m.D

def Clock.read (m : Clock) (x : Word) (j i : ℕ) := m.machine.run m.C m.D x j i

theorem Clock.length (m : Clock) (x : Word) (j i : ℕ) :
    (m.read x j i).length ≤ m.fuel x := m.machine.run_length _ _ _ _ _

structure Driver where
  draw : Clock
  width : Clock
  port : Clock
  rhs : Clock

namespace Driver

variable (P : Driver)

def rowWord (x : Word) (j : ℕ) := trim (digits (P.draw.read x (j/256) 0))

def rawWidth (x : Word) (j : ℕ) :=
  (P.width.read x (val (P.rowWord x j)) 0).length

def columnWord (x : Word) (j : ℕ) (a : Fin 4) :=
  if a.val < P.rawWidth x j
  then trim (digits (P.port.read x (val (P.rowWord x j)) a.val)) else []

def key (x : Word) (j : ℕ) : Key :=
  (⟨P.rawWidth x j % 5,Nat.mod_lt _ (by decide)⟩,
    (P.rhs.read x (val (P.rowWord x j)) 0).length == 1,
    ⟨j%256,Nat.mod_lt _ (by decide)⟩)

def arithmetic (T : Table) (x : Word) (j : ℕ) (i : Field) : Run :=
  calcBits (P.rowWord x j) (P.columnWord x j) (field (tableAt T (P.key x j)) i)

/-- `val` interprets the resulting binary strings. -/
def execute (T : Table) (x : Word) (j : ℕ) : Record :=
  let p := tableAt T (P.key x j)
  let out i := val (P.arithmetic T x j i).out
  ⟨out none,fun a => out (some a),p.single,p.rhs⟩

/-- The selector is finite. There are seven stack calls at most, accounting
for the draw, width, right-hand side and four ports. Each stack clock also
bounds the lengths of the numerical stacks and emitted word. The factor
allows repeated copying, low-bit extraction, and trimming of those words. -/
def overhead (x : Word) :=
  8 + 32 * ((x.length+1) + P.draw.fuel x + P.width.fuel x + P.rhs.fuel x + 4*P.port.fuel x)

def time (T : Table) (x : Word) (j : ℕ) :=
  P.overhead x + (1 + ∑ i, (P.arithmetic T x j i).ticks)

structure Implements (F : Family) : Prop where
  name : ∀ x j, stackNumber (P.draw.read x j 0) =
    ((F x).draw (fun i => Flat.bits j i.val)).val
  arity : ∀ x (r : Fin (F x).rows), (P.width.read x r.val 0).length = (F x).arity r
  port : ∀ x (r : Fin (F x).rows) (i : Fin ((F x).arity r)),
    stackNumber (P.port.read x r.val i.val) = ((F x).port r i).val
  parity : ∀ x (r : Fin (F x).rows), ((P.rhs.read x r.val 0).length == 1) = (F x).rhs r

variable {F : Family}

theorem exists_driver (u : Uniform F) : ∃ P : Driver, P.Implements F := by
  obtain ⟨f,⟨M,a,b,e⟩,hf⟩ := u.draw
  obtain ⟨g,⟨N,c,d,j⟩,hg⟩ := u.arity
  obtain ⟨v,⟨V,p,q,l⟩,hv⟩ := u.port
  obtain ⟨w,⟨W,z,y,m⟩,hw⟩ := u.rhs
  refine ⟨⟨⟨M,a,b⟩,⟨N,c,d⟩,⟨V,p,q⟩,⟨W,z,y⟩⟩, ?_⟩
  constructor
  · intro x r
    exact (congrArg stackNumber (e x r 0)).trans (hf x r)
  · intro x r
    exact (congrArg List.length (j x r.val 0)).trans (hg x r)
  · intro x r i
    exact (congrArg stackNumber (l x r.val i.val)).trans (hv x r i)
  · intro x r
    exact (congrArg (fun t => t.length == 1) (m x r.val 0)).trans (hw x r)

variable {P} (H : P.Implements F)
include H

theorem rowWord_eq (x : Word) (j : ℕ) : P.rowWord x j = (source (F x) j).val.bits := by
  rw [rowWord,emitted,H.name]
  rfl

theorem rawWidth_eq (x : Word) (j : ℕ) :
    P.rawWidth x j = (F x).arity (source (F x) j) := by
  rw [rawWidth,rowWord_eq H,val_bits,H.arity]

theorem columnWord_eq (x : Word) (j : ℕ) :
    P.columnWord x j = fun i => (columns (F x) (source (F x) j) i).bits := by
  funext i
  rw [columnWord,rawWidth_eq H,rowWord_eq H,val_bits]
  unfold columns
  split
  · rename_i hi
    exact (emitted _).trans (congrArg Nat.bits (H.port x (source (F x) j) ⟨i.val,hi⟩))
  · exact Nat.zero_bits.symm

theorem key_eq (h : ∀ x, ArityFour (F x)) (x : Word) (j : ℕ) :
    P.key x j = select (F x) (h x) j := by
  have hn := Nat.lt_succ_of_le (h x (source (F x) j))
  simp [key,rawWidth_eq H,rowWord_eq H,val_bits,H.parity,select,Nat.mod_eq_of_lt hn]

theorem execute_eq (T : Table) (h : ∀ x, ArityFour (F x)) (x : Word) (j : ℕ) :
    P.execute T x j = readRow T (F x) (h x) j := by
  simp only [execute,arithmetic,calcBits_correct,rowWord_eq H,columnWord_eq H,val_bits,key_eq H h]
  rfl

theorem time_eq (T : Table) (h : ∀ x, ArityFour (F x)) (x : Word) (j : ℕ) :
    P.time T x j = P.overhead x + steps T (F x) (h x) j := by
  simp only [time,arithmetic,rowWord_eq H,columnWord_eq H,key_eq H h]
  rfl

end Driver

/-- Polynomial bounds closed under the finite additions and constant
multiplications used when sequencing subroutines. -/
def Bounded (f : Word → ℕ) : Prop :=
  ∃ C D : ℕ, ∀ x, f x ≤ C*(x.length+1)^D

theorem Bounded.add {f g : Word → ℕ} (hf : Bounded f) (hg : Bounded g) :
    Bounded (fun x => f x + g x) := by
  obtain ⟨C,d,hf⟩ := hf
  obtain ⟨K,e,hg⟩ := hg
  refine ⟨C+K,d+e,fun x => ?_⟩
  rw [add_mul]
  exact Nat.add_le_add ((hf x).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))))
    ((hg x).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))))

theorem Bounded.scale {f : Word → ℕ} (hf : Bounded f) (n : ℕ) :
    Bounded (fun x => n*f x) := by
  obtain ⟨C,d,hf⟩ := hf
  exact ⟨n*C,d,fun x => by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (hf x)⟩

theorem Clock.bounded (m : Clock) : Bounded m.fuel := ⟨m.C,m.D,fun _ => le_rfl⟩

theorem Driver.overhead_bound (P : Driver) : Bounded P.overhead := by
  have hx : Bounded (fun x => x.length + 1) := ⟨1,1,fun _ => by simp⟩
  have hc : Bounded (fun _ => 8) := ⟨8,0,fun _ => by simp⟩
  exact hc.add (((((hx.add P.draw.bounded).add P.width.bounded).add P.rhs.bounded).add
    (P.port.bounded.scale 4)).scale 32)

/-- All input and tape quantifiers follow the finite program and its
polynomial clock. The table is the same at every input. -/
theorem polynomial_driver {F : Family} (u : Uniform F) (T : Table)
    (h : ∀ x, ArityFour (F x)) :
    ∃ (P : Driver) (C D : ℕ), P.Implements F ∧ ∀ x j,
      P.execute T x j = readRow T (F x) (h x) j ∧
      P.time T x j ≤ C*(x.length+1)^D ∧ ∀ a,
      ((P.execute T x j).label a).size ≤ C*(x.length+1)^D ∧
      (P.execute T x j).name.size ≤ C*(x.length+1)^D := by
  obtain ⟨P,H⟩ := Driver.exists_driver u
  obtain ⟨A,d,he⟩ := readRow_cost u T h
  have hA : Bounded (fun x => A*(x.length+1)^d) := ⟨A,d,fun _ => le_rfl⟩
  obtain ⟨C,D,hb⟩ := P.overhead_bound.add hA
  refine ⟨P,C,D,H,fun x j => ?_⟩
  rw [Driver.execute_eq H T h, Driver.time_eq H T h]
  have hstep := he x j
  have hlim : A*(x.length+1)^d ≤ C*(x.length+1)^D :=
    (Nat.le_add_left _ _).trans (hb x)
  exact ⟨rfl,(Nat.add_le_add_left hstep.1 _).trans (hb x),
    fun a => ⟨((hstep.2 a).1).trans hlim,((hstep.2 a).2).trans hlim⟩⟩

end PZK.Binary

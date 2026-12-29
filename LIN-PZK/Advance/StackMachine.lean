import LinearTest.BitTable

/-! # Polynomial clocks on deterministic binary stack machines

The first three stacks initially contain the input, the low random bits
and the low bits of a port index, respectively. The remaining stacks
are empty. Each transition consults the finite state and one top symbol
per stack (with a distinguished empty observation), removes these
symbols where present, pushes at most two bits on each stack, and
emits at most one letter. A machine may idle by replacing the popped
bits and emitting no letters. There is no inspection of the runtime
clock, stack lengths or unread contents. -/
namespace LinearTest.PolyStack

abbrev Word := List Bool
abbrev Input := Word × ℕ × ℕ

def budget (C D : ℕ) (x : Word) : ℕ := C * (x.length + 1)^D

def lowBits (n r : ℕ) : Word := List.ofFn fun i : Fin n => Flat.bits r i.val

@[simp] theorem lowBits_length (n r : ℕ) : (lowBits n r).length = n := List.length_ofFn

theorem lowBits_congr {n r s : ℕ} (h : ∀ i < n, Flat.bits r i = Flat.bits s i) :
    lowBits n r = lowBits n s :=
  congrArg List.ofFn (funext fun i => h i.val i.isLt)

structure Machine where
  states : ℕ
  work : ℕ
  alphabet : ℕ
  initial : Fin states
  table : (Fin states × (Fin (work+3) → Option Bool)) →
    Fin states × (Fin (work+3) → Word) × List (Fin alphabet)
  push_bound : ∀ a i, ((table a).2.1 i).length ≤ 2
  emit_bound : ∀ a, (table a).2.2.length ≤ 1

namespace Machine
variable (M : Machine)

abbrev Stack := Fin (M.work+3)
abbrev Config := Fin M.states × (M.Stack → Word) × List (Fin M.alphabet)

def load (n : ℕ) (u : Input) (i : M.Stack) : Word :=
  if i.val = 0 then u.1 else
  if i.val = 1 then lowBits n u.2.1 else
  if i.val = 2 then lowBits n u.2.2 else []

def start (n : ℕ) (u : Input) : M.Config := (M.initial,M.load n u,[])

def see (c : M.Config) : Fin M.states × (M.Stack → Option Bool) :=
  (c.1,fun i => (c.2.1 i).head?)

/-- The third data field stores the output in reverse chronological order.
It is never read by the transition table. -/
def step (c : M.Config) : M.Config :=
  let a := M.table (M.see c)
  (a.1,fun i => a.2.1 i ++ (c.2.1 i).tail,a.2.2 ++ c.2.2)

def execute (n : ℕ) (u : Input) : M.Config := M.step^[n] (M.start n u)

def output (c : M.Config) : List ℕ := c.2.2.reverse.map Fin.val

def run (C D : ℕ) (x : Word) (r j : ℕ) : List ℕ :=
  M.output (M.execute (budget C D x) (x,r,j))

theorem run_congr (C D : ℕ) (x : Word) {r s j k : ℕ}
    (hr : ∀ i < budget C D x, Flat.bits r i = Flat.bits s i)
    (hj : ∀ i < budget C D x, Flat.bits j i = Flat.bits k i) :
    M.run C D x r j = M.run C D x s k := by
  have hi : M.load (budget C D x) (x,r,j) = M.load (budget C D x) (x,s,k) := by
    funext i
    simp only [load,lowBits_congr hr,lowBits_congr hj]
  unfold run execute start
  rw [hi]

theorem step_output (c : M.Config) :
    (M.step c).2.2.length ≤ c.2.2.length + 1 := by
  simp only [step,List.length_append]
  exact (Nat.add_le_add_right (M.emit_bound _) _).trans_eq (Nat.add_comm _ _)

theorem time_output (n : ℕ) (c : M.Config) :
    (M.step^[n] c).2.2.length ≤ c.2.2.length + n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (M.step_output _).trans (Nat.succ_le_succ ih)

theorem run_length (C D : ℕ) (x : Word) (r j : ℕ) :
    (M.run C D x r j).length ≤ budget C D x := by
  rw [run,output,List.length_map,List.length_reverse]
  exact (M.time_output _ (M.start _ _)).trans_eq (Nat.zero_add _)

theorem run_alphabet (C D : ℕ) (x : Word) (r j : ℕ)
    {a : ℕ} (ha : a ∈ M.run C D x r j) : a < M.alphabet := by
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp ha
  exact z.isLt

end Machine

def Computes (f : Word → ℕ → ℕ → List ℕ) : Prop :=
  ∃ (M : Machine) (C D : ℕ), ∀ x r j, M.run C D x r j = f x r j

end LinearTest.PolyStack

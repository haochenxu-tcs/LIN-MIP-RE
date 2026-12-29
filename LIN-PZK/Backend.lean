import Words

/-! Finite-control programs acting on a bank of binary stacks. The halt
signal is a missing control state. Each live step pops one symbol from
each nonempty stack and pushes at most two. -/
noncomputable section
namespace Bridge
open Fast
open scoped Classical

abbrev Patch := {w : Word // w.length ≤ 2}

structure Core (I : Type) where
  Q : Type
  [fq : Finite Q]
  start : Q
  tick : Q → (I → Option Bool) → Option Q × (I → Patch)

attribute [instance] Core.fq

variable {I J H : Type} {e : Env}

def heads (s : I → Word) := fun i => (s i).head?
def bump (s : I → Word) (p : I → Patch) := fun i => (p i).val ++ (s i).tail

def empty (I : Type) : I → Word := fun _ => []

def put (w : Word) (s : I → Word) : Option I → Word :=
  fun i => Option.elim i w s

namespace Core
variable (C : Core I)

def step (q : C.Q) (s : I → Word) : Option C.Q × (I → Word) :=
  let p := C.tick q (heads s)
  (p.1,bump s p.2)

inductive Trace : ℕ → (Option C.Q × (I → Word)) → (Option C.Q × (I → Word)) → Prop
  | refl (u) : Trace 0 u u
  | cons (q : C.Q) (s : I → Word) {n u} (ht : Trace n (C.step q s) u) :
      Trace (n+1) (some q,s) u

def Runs (n : ℕ) (s t : I → Word) : Prop :=
  C.Trace n (some C.start,s) (none,t)
end Core

/-- All private stacks must be returned empty, so the same code may run
again inside a loop without allocating any stacks dynamically. -/
def Can (e : Env) {I : Type} (s t : e.X → I → Word) : Prop :=
  ∃ (H : Type) (_ : Finite H) (C : Core (I ⊕ H)) (n : e.X → ℕ), Small e n ∧
    ∀ x, C.Trace (n x) (some C.start,Sum.elim (s x) (empty H)) (none,Sum.elim (t x) (empty H))

/-- The argument stacks are read-only at subroutine boundaries. -/
def Realizes (e : Env) {I : Type} (s : e.X → I → Word) (f : e.X → Word) : Prop :=
  Can e (fun x => put [] (s x)) (fun x => put (f x) (s x))

end Bridge

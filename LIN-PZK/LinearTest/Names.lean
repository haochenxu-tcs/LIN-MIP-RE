import LinearTest.Parity
import Mathlib.Tactic.DeriveFintype

/-!
# Finite names for the parity compiler (P 3.1)

An occurrence t determines one word. Interior vertices, edges and crossings
are private to t. Vertices at the two ends of each path use the same global
letter. Naming the seven auxiliaries of a split separately from those on an
edge ensures distinctness even if a native letter occurs more than once.
-/
namespace LinearTest.Names
open Parity Gadgets

inductive Key (I T : Type) (L : ℕ)
  | Y (i : I) | Z (i : I) | X (i : I) | K (i : I)
  | endpt (b : Bool)
  | inside (t : T) (b : Bool) (k : Fin (L+1))
  deriving DecidableEq, Fintype

inductive Edge (I T : Type) (L : ℕ)
  | q (i : I) | p (i : I)
  | step (t : T) (b : Bool) (k : Fin (L+1))
  deriving DecidableEq, Fintype

inductive Var (I T : Type) (L : ℕ)
  | f
  | x (a : Key I T L)
  | y (a : Key I T L)
  | z (a : Key I T L)
  | w (a : Key I T L)
  | swap (a : Key I T L) (k : Fin 7)
  | slack (e : Edge I T L)
  | aux (e : Edge I T L) (k : Fin 7)
  | cross (t : T) (j k : Fin (L+1))
  deriving DecidableEq, Fintype

variable {I T G : Type} {L : ℕ}

def pos (L n : ℕ) : Fin (L+1) := ⟨min n L, by omega⟩

def vertex (L : ℕ) (t : T) (b : Bool) (n k : ℕ) : Key I T L :=
  if k = 0 ∨ k = n then .endpt b else .inside t b (pos L k)

def toTriple (R : Var I T L → G) (r : Triple (Var I T L)) : Triple G :=
  (R r.1,R r.2.1,R r.2.2)

def seven (r : Fin 7 → G) : Seven G := ⟨r 0,r 1,r 2,r 3,r 4,r 5,r 6⟩

def base (a : Key I T L) : List (Triple (Var I T L)) :=
  (.x a,.y a,.z a) :: (.x a,.f,.w a) ::
    six .f (.y a) (.z a) (seven (.swap a))

def gadget (a b c : Key I T L) (e : Edge I T L) : List (Triple (Var I T L)) :=
  base a ++ base b ++ base c ++
    ((.y b,.z c,.slack e) :: six (.w a) (.y b) (.z c) (seven (.aux e)))

def crosses (L : ℕ) (t : T) (i : I) (k : ℕ) : List I → List (Triple (Var I T L))
  | [] => []
  | h :: s => (.x (.Y h),.x (.Z i),.cross t (pos L k) (pos L s.length)) :: crosses L t i k s

def portsOf (L : ℕ) (t : T) : List I → List (Triple (Var I T L))
  | [] => []
  | i :: s => crosses L t i s.length s ++
    [(.x (.X i),.x (.Y i),.x (.Z i))] ++
    gadget (.endpt false) (.Z i) (.K i) (.q i) ++
    gadget (.endpt true) (.K i) (.X i) (.p i) ++ portsOf L t s

def chain (L : ℕ) (t : T) (b : Bool) (n : ℕ) : List I → List (Triple (Var I T L))
  | [] => []
  | i :: s => gadget (.Z i) (vertex L t b n s.length)
      (vertex L t b n (s.length + 1)) (.step t b (pos L s.length)) ++ chain L t b n s

def emit (L : ℕ) (t : T) (w : List I) : List (Triple (Var I T L)) :=
  portsOf L t w ++ chain L t true w.length w ++ chain L t false w.length w

def Distinct (l : List (Triple G)) : Prop :=
  ∀ r ∈ l, r.1 ≠ r.2.1 ∧ r.1 ≠ r.2.2 ∧ r.2.1 ≠ r.2.2

theorem append {l m : List (Triple G)} (a : Distinct l) (b : Distinct m) : Distinct (l ++ m) :=
  fun r hr => (List.mem_append.mp hr).elim (a r) (b r)

theorem base_distinct (a : Key I T L) : Distinct (base a) := by
  intro r hr
  simp only [base,six,seven,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with h|h|h|h|h|h|h|h <;> subst r <;> simp

theorem gadget_distinct (a b c : Key I T L) (e : Edge I T L) :
    Distinct (gadget a b c e) := by
  apply append (append (append (base_distinct a) (base_distinct b)) (base_distinct c))
  intro r hr
  simp only [six,seven,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with h|h|h|h|h|h|h <;> subst r <;> simp

theorem crosses_distinct (L : ℕ) (t : T) (i : I) (k : ℕ) (w : List I) :
    Distinct (crosses L t i k w) := by
  induction w with
  | nil => simp [Distinct,crosses]
  | cons j s ih =>
    intro r hr
    rcases List.mem_cons.mp hr with h|h
    · subst r; simp
    · exact ih r h

theorem ports_distinct (L : ℕ) (t : T) (w : List I) : Distinct (portsOf L t w) := by
  induction w with
  | nil => simp [Distinct,portsOf]
  | cons i s ih =>
    rw [portsOf]
    refine append (append (append (append (crosses_distinct _ _ _ _ _) ?_)
      (gadget_distinct _ _ _ _)) (gadget_distinct _ _ _ _)) ih
    intro r hr
    rw [List.mem_singleton] at hr
    subst r; simp

theorem chain_distinct (L : ℕ) (t : T) (b : Bool) (n : ℕ) (w : List I) :
    Distinct (chain L t b n w) := by
  induction w with
  | nil => simp [Distinct,chain]
  | cons i s ih => exact append (gadget_distinct _ _ _ _) ih

theorem emit_distinct (L : ℕ) (t : T) (w : List I) : Distinct (emit L t w) :=
  append (append (ports_distinct _ _ _) (chain_distinct _ _ _ _ _)) (chain_distinct _ _ _ _ _)

end LinearTest.Names

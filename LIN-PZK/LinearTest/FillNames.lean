import LinearTest.Names
import LinearTest.Realization
import Mathlib.Tactic.FinCases

/-!
# Writing simultaneous parity witnesses to finite names (P 3.1)

A global assignment and one private assignment per sampled word determine
a single involution on every finite variable name. The ordered list of
evaluated triples is preserved exactly, including multiplicity. The same
construction also handles the empty word and repeated native letters.
-/

namespace LinearTest.Names
open Parity Gadgets
variable {I T G : Type} [Group G] {L : ℕ}

namespace Write

def component (r : Seven G) (i : Fin 7) : G :=
  match i.val with
  | 0 => r.r₁
  | 1 => r.r₂
  | 2 => r.r₃
  | 3 => r.r₄
  | 4 => r.r₅
  | 5 => r.r₆
  | _ => r.r₇

theorem component_sq (r : Seven G) (h : r.Involutive) (i : Fin 7) :
    component r i * component r i = 1 := by
  fin_cases i
  · exact h.h₁
  · exact h.h₂
  · exact h.h₃
  · exact h.h₄
  · exact h.h₅
  · exact h.h₆
  · exact h.h₇

def path (B : Local G) (b : Bool) : Path G := if b then B.p else B.q

variable (A : Global I G) (B : T → Local G)

def endpoint (b : Bool) : Letter G := if b then A.P else A.Q

def letter : Key I T L → Letter G
  | .Y i => A.Y i
  | .Z i => A.Z i
  | .X i => A.X i
  | .K i => A.K i
  | .endpt b => endpoint A b
  | .inside t b k => (path (B t) b).v k.val

def aux : Edge I T L → Aux G
  | .q i => A.qAux i
  | .p i => A.pAux i
  | .step t b k => (path (B t) b).t k.val

def assignment : Var I T L → G
  | .f => A.f
  | .x a => (letter A B a).x
  | .y a => (letter A B a).p.y
  | .z a => (letter A B a).p.z
  | .w a => (letter A B a).p.w
  | .swap a i => component (letter A B a).p.swapWitness i
  | .slack e => (aux A B e).slack
  | .aux e i => component (aux A B e).r i
  | .cross t j k => (B t).s j.val k.val

theorem involution (a : Var I T L) :
    assignment A B a * assignment A B a = 1 := by
  cases a with
  | f => exact A.hf
  | x a => exact (letter A B a).hx
  | y a => exact (letter A B a).hy
  | z a => exact (letter A B a).hz
  | w a => exact (letter A B a).hw
  | swap a i => exact component_sq _ (letter A B a).hswap i
  | slack e => exact (aux A B e).hslack
  | aux e i => exact component_sq _ (aux A B e).hr i
  | cross t j k => exact (B t).hs j.val k.val

theorem map_gadget (a b c : Key I T L) (e : Edge I T L) :
    (gadget a b c e).map (toTriple (assignment A B)) =
      expand A.f (letter A B a) (letter A B b) (letter A B c) (aux A B e) := rfl

theorem pos_val {k : ℕ} (hk : k ≤ L) : (pos L k).val = k := min_eq_left hk

theorem map_crosses (t : T) (i : I) (k : ℕ) (w : List I) (hk : k ≤ L)
    (hw : w.length ≤ L) :
    (crosses L t i k w).map (toTriple (assignment A B)) =
      crossings A (B t) (A.Z i).x k w := by
  induction w with
  | nil => rfl
  | cons j s ih =>
    have hs : s.length ≤ L := by simp only [List.length_cons] at hw; omega
    rw [crosses,List.map_cons,crossings,ih hs]
    simp only [toTriple,assignment,letter,pos_val hk,pos_val hs]

theorem map_ports (t : T) (w : List I) (hw : w.length ≤ L) :
    (portsOf L t w).map (toTriple (assignment A B)) = ports A (B t) w := by
  induction w with
  | nil => rfl
  | cons i s ih =>
    have hs : s.length ≤ L := by simp only [List.length_cons] at hw; omega
    simp only [portsOf,ports,List.map_append,map_gadget,map_crosses A B t i s.length s hs hs,
      ih hs]
    rfl

theorem letter_vertex (t : T) (b : Bool) (n k : ℕ) (hk : k ≤ L)
    (h0 : (path (B t) b).v 0 = endpoint A b)
    (hn : (path (B t) b).v n = endpoint A b) :
    letter A B (vertex L t b n k) = (path (B t) b).v k := by
  unfold vertex
  split
  · rename_i h
    rcases h with rfl|rfl
    · exact h0.symm
    · exact hn.symm
  · simp only [letter,pos_val hk]

theorem map_chain (t : T) (b : Bool) (n : ℕ) (w : List I) (hw : w.length ≤ L)
    (h0 : (path (B t) b).v 0 = endpoint A b)
    (hn : (path (B t) b).v n = endpoint A b) :
    (chain L t b n w).map (toTriple (assignment A B)) = steps A (path (B t) b) w := by
  induction w with
  | nil => rfl
  | cons i s ih =>
    have hs : s.length ≤ L := by simp only [List.length_cons] at hw; omega
    rw [chain,List.map_append,map_gadget,steps,ih hs,
      letter_vertex A B t b n s.length hs h0 hn,
      letter_vertex A B t b n (s.length + 1) hw h0 hn]
    simp only [letter,aux,pos_val hs]

theorem map_emit (t : T) (w : List I) (hw : w.length ≤ L)
    (hp : (B t).p.v 0 = A.P) (hp' : (B t).p.v w.length = A.P)
    (hq : (B t).q.v 0 = A.Q) (hq' : (B t).q.v w.length = A.Q) :
    (emit L t w).map (toTriple (assignment A B)) = rows A (B t) w := by
  rw [emit,List.map_append,List.map_append,map_ports A B t w hw,
    map_chain A B t true w.length w hw hp hp',map_chain A B t false w.length w hw hq hq']
  rfl

end Write

theorem fill (L : ℕ) (w : T → List I) (hw : ∀ t, (w t).length ≤ L)
    (A : Global I G)
    (ha : ∀ t, ∃ B : Local G, B.p.v 0 = A.P ∧ B.p.v (w t).length = A.P ∧
      B.q.v 0 = A.Q ∧ B.q.v (w t).length = A.Q ∧ Satisfied (rows A B (w t))) :
    ∃ R : Var I T L → G, (∀ a, R a * R a = 1) ∧
      (∀ i, R (.x (.Y i)) = (A.Y i).x) ∧
      ∀ t, Satisfied ((emit L t (w t)).map (toTriple R)) := by
  choose B hB using ha
  refine ⟨Write.assignment A B, Write.involution A B, fun _ => rfl, fun t => ?_⟩
  obtain ⟨hp,hp',hq,hq',hs⟩ := hB t
  rw [Write.map_emit A B t (w t) (hw t) hp hp' hq hq']
  exact hs

end LinearTest.Names

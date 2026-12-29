import Recovery.TimeEager
import LinearTest.Names
import Mathlib.Data.Finite.Sum

/-! # Columnwise implementation of the parity gadgets

A letter and a word occurrence may have arbitrarily long binary names.
Each output variable contains at most one such name and fixed auxiliary
tags. All the gadget choices commute with reading a column. There is no
test for equality of the full names during expansion.
-/
namespace LinearTest.Time.Encode
open Parity Names
variable {A B I T : Type} {L m : ℕ}

def key (f : I → A) (g : T → B) : Key I T L → Key A B L
  | .Y i => .Y (f i)
  | .Z i => .Z (f i)
  | .X i => .X (f i)
  | .K i => .K (f i)
  | .endpt b => .endpt b
  | .inside t b j => .inside (g t) b j

def edge (f : I → A) (g : T → B) : Edge I T L → Edge A B L
  | .q i => .q (f i)
  | .p i => .p (f i)
  | .step t b j => .step (g t) b j

def rename (f : I → A) (g : T → B) : Var I T L → Var A B L
  | .f => .f
  | .x a => .x (key f g a)
  | .y a => .y (key f g a)
  | .z a => .z (key f g a)
  | .w a => .w (key f g a)
  | .swap a j => .swap (key f g a) j
  | .slack e => .slack (edge f g e)
  | .aux e j => .aux (edge f g e) j
  | .cross t i j => .cross (g t) i j

def triple (f : I → A) (g : T → B) (r : Triple (Var I T L)) : Triple (Var A B L) :=
  (rename f g r.1,rename f g r.2.1,rename f g r.2.2)

variable (f : I → A) (g : T → B)

theorem vertex_ok (t : T) (b : Bool) (n k : ℕ) :
    key f g (vertex L t b n k) = vertex L (g t) b n k := by
  unfold vertex
  split <;> rfl

theorem gadget_ok (a b c : Key I T L) (e : Edge I T L) :
    (gadget a b c e).map (triple f g) =
      gadget (key f g a) (key f g b) (key f g c) (edge f g e) := rfl

theorem crosses_ok (t : T) (i : I) (k : ℕ) (w : List I) :
    (crosses L t i k w).map (triple f g) = crosses L (g t) (f i) k (w.map f) := by
  induction w with
  | nil => rfl
  | cons h w ih =>
    rw [crosses,List.map_cons,ih,List.map_cons,crosses,List.length_map]
    rfl

theorem ports_ok (t : T) (w : List I) :
    (portsOf L t w).map (triple f g) = portsOf L (g t) (w.map f) := by
  induction w with
  | nil => rfl
  | cons h w ih =>
    simp only [portsOf,List.map_append,List.map_cons,List.length_map,
      crosses_ok,gadget_ok,ih]
    rfl

theorem chain_ok (t : T) (b : Bool) (n : ℕ) (w : List I) :
    (chain L t b n w).map (triple f g) = chain L (g t) b n (w.map f) := by
  induction w with
  | nil => rfl
  | cons h w ih =>
    simp only [chain,List.map_append,List.map_cons,List.length_map,
      gadget_ok,vertex_ok,ih]
    rfl

theorem emit_ok (t : T) (w : List I) :
    (emit L t w).map (triple f g) = emit L (g t) (w.map f) := by
  simp only [emit,List.map_append,ports_ok,chain_ok,List.length_map]

def get (k : Fin m) (x : Bus A m) := x k

variable (φ : I ↪ Bus A m)

def symbol (k : Fin m) (i : I) := φ i k

theorem symbol_exact (u v : I) :
    (∀ k, symbol φ k u = symbol φ k v) ↔ u = v :=
  ⟨fun h => φ.injective (funext h),fun h => by rw [h]; exact fun _ => rfl⟩

variable (ψ : T ↪ Bus B m)

theorem key_exact (hm : 0 < m) (u v : Key I T L) :
    (∀ k, key (symbol φ k) (symbol ψ k) u = key (symbol φ k) (symbol ψ k) v) ↔ u = v := by
  letI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  cases u <;> cases v <;> simp [key,forall_and,symbol_exact φ,symbol_exact ψ]

theorem edge_exact (hm : 0 < m) (u v : Edge I T L) :
    (∀ k, edge (symbol φ k) (symbol ψ k) u = edge (symbol φ k) (symbol ψ k) v) ↔ u = v := by
  letI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  cases u <;> cases v <;> simp [edge,forall_and,symbol_exact φ,symbol_exact ψ]

set_option maxHeartbeats 600000 in
theorem rename_exact (hm : 0 < m) (u v : Var I T L) :
    (∀ k, rename (symbol φ k) (symbol ψ k) u = rename (symbol φ k) (symbol ψ k) v) ↔ u = v := by
  letI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  cases u <;> cases v <;> simp [rename,forall_and,key_exact φ ψ hm,edge_exact φ ψ hm,symbol_exact ψ]

def bobName (x : Option (Var I T L)) : Bus (Option (Var A B L)) m :=
  fun k => x.map (rename (symbol φ k) (symbol ψ k))

theorem bobName_exact (hm : 0 < m) :
    Function.Injective (bobName φ ψ (L:=L) (A:=A) (B:=B) (m:=m)) := by
  letI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  intro x y h
  have e : ∀ k, bobName φ ψ x k = bobName φ ψ y k := congrFun h
  cases x <;> cases y <;> simp [bobName,rename_exact φ ψ hm] at e ⊢
  exact e

end LinearTest.Time.Encode



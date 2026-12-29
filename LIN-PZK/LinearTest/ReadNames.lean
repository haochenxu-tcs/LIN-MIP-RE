import LinearTest.Names
import LinearTest.Sampling

/-!
# Read every emitted occurrence under an arbitrary reflection assignment
-/
namespace LinearTest.Names
open Parity Gadgets
variable {I T G : Type} [Group G] {L : ℕ}

variable (R : Var I T L → G) (h : ∀ a, R a * R a = 1)

def letter (a : Key I T L) : Letter G :=
  ⟨R (.x a), ⟨R (.y a),R (.z a),R (.w a),seven (fun k => R (.swap a k))⟩,h _,h _,h _,h _,
    ⟨h _,h _,h _,h _,h _,h _,h _⟩⟩

def edge (a : Edge I T L) : Aux G :=
  ⟨R (.slack a),h _,seven (fun k => R (.aux a k)),⟨h _,h _,h _,h _,h _,h _,h _⟩⟩

def sharedData : Global I G :=
  ⟨fun i => letter R h (.Y i), fun i => letter R h (.Z i), fun i => letter R h (.X i),
    fun i => letter R h (.K i),letter R h (.endpt true),letter R h (.endpt false),
    R .f,h _,fun i => edge R h (.q i),fun i => edge R h (.p i)⟩

def path (t : T) (b : Bool) (n : ℕ) : Path G :=
  ⟨fun k => letter R h (vertex L t b n k), fun k => edge R h (.step t b (pos L k))⟩

def localData (t : T) (n : ℕ) : Local G :=
  ⟨path R h t true n, path R h t false n, fun i j => R (.cross t (pos L i) (pos L j)),
   fun _ _ => h _⟩

theorem ends (t : T) (n : ℕ) :
    (localData R h t n).p.v 0 = (sharedData R h).P ∧
    (localData R h t n).p.v n = (sharedData R h).P ∧
    (localData R h t n).q.v 0 = (sharedData R h).Q ∧
    (localData R h t n).q.v n = (sharedData R h).Q := by
  simp [localData,path,sharedData,vertex]

theorem map_gadget (a b c : Key I T L) (e : Edge I T L) :
    (gadget a b c e).map (toTriple R) =
      expand (R .f) (letter R h a) (letter R h b) (letter R h c) (edge R h e) := rfl

theorem map_crosses (t : T) (n : ℕ) (i : I) (k : ℕ) (w : List I) :
    (crosses L t i k w).map (toTriple R) =
      crossings (sharedData R h) (localData R h t n) ((sharedData R h).Z i).x k w := by
  induction w with
  | nil => rfl
  | cons i s ih => rw [crosses, List.map_cons, ih, crossings]; rfl

theorem map_ports (t : T) (n : ℕ) (w : List I) :
    (portsOf L t w).map (toTriple R) = ports (sharedData R h) (localData R h t n) w := by
  induction w with
  | nil => rfl
  | cons i s ih =>
    simp only [portsOf, List.map_append, map_crosses R h t n, map_gadget R h, ih, ports]
    rfl

theorem map_chain (t : T) (b : Bool) (n : ℕ) (w : List I) :
    (chain L t b n w).map (toTriple R) = steps (sharedData R h) (path R h t b n) w := by
  induction w with
  | nil => rfl
  | cons i s ih =>
    rw [chain, List.map_append, map_gadget R h, ih, steps]
    rfl

theorem map_emit (t : T) (w : List I) :
    (emit L t w).map (toTriple R) = rows (sharedData R h) (localData R h t w.length) w := by
  simp only [emit,List.map_append,map_ports R h t w.length,map_chain R h]
  rfl

open Finset
open scoped BigOperators
include h in
theorem native_bound [Fintype T] [Nonempty T] {d : G → G → ℝ} (hd : BiInvariant d)
    (w : T → List I) (hw : ∀ t, (w t).length ≤ L) {b : ℕ}
    (hb : L * (L + 249) ≤ 2 * 2^b) (o : G) :
    (𝔼 t, d (Words.word (fun i => R (.x (.Y i))) (w t)) 1 ^ 2) ≤
      64 * ((2:ℝ)^b)^2 * (((𝔼 t, 𝔼 i, sample (emit L t (w t))
        (fun r => padded d o (toTriple R r) ^ 2) (d o 1 ^ 2) (slot b i).val) + d o 1 ^ 2) / 2) := by
  have hmain := averaged (sharedData R h) hd (fun t => localData R h t (w t).length)
    w o hw hb (fun t => (ends R h t _).1) (fun t => (ends R h t _).2.1)
    (fun t => (ends R h t _).2.2.1) (fun t => (ends R h t _).2.2.2)
  have hslot (t : T) (n : ℕ) :
      sample (rows (sharedData R h) (localData R h t (w t).length) (w t))
        (fun r => padded d o r ^ 2) (d o 1 ^ 2) n =
      sample (emit L t (w t)) (fun r => padded d o (toTriple R r) ^ 2) (d o 1 ^ 2) n := by
    rw [← map_emit]
    simp [sample]
  simp only [sampledCost,hslot] at hmain
  exact hmain

end LinearTest.Names

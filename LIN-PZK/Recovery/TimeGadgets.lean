import Recovery.TimeNames
import Recovery.TimeRows

/-! # A single-pass implementation of the bounded-word parity compiler

All input lanes have the length of the word tape. The alphabet of a
column and the word bound are parameters of the fixed program. Given
the tape, the word and the two branch bits plus slot, this program
emits the shape, the sign and all Bob names of the sampled row. A
singleton uses its first port only. A short list falls back to the pin.
-/
namespace LinearTest.Time.Encode
open Parity Names

variable {A B V : Type} {L b t m : ℕ}

abbrev Short (A : Type) (L : ℕ) := {w : List A // w.length ≤ L}

theorem finite_short (A : Type) [Fintype A] (L : ℕ) : Finite (Short A L) := by
  let f : Short A L → Fin (L+1) × (Fin L → Option A) :=
    fun w => (⟨w.val.length,Nat.lt_succ_of_le w.property⟩,fun i => w.val[i.val]?)
  apply Finite.of_injective f
  intro v w h
  apply Subtype.ext
  have he : v.val.length = w.val.length := congrArg (fun u => u.1.val) h
  apply List.ext_getElem he
  intro i hi hj
  have e : v.val[i]? = w.val[i]? := congrArg (fun u => u.2 ⟨i,hi.trans_le v.property⟩) h
  rw [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] at e
  exact Option.some.inj e

abbrev Out (V : Type) := Bool × Bool × (Fin 4 → Option V)

def form (r : Option (Triple V)) (j : Option V) (a c : Bool) : Out V :=
  if a then
    match r with
    | some h => (false,false,![some h.1,some h.2.1,some h.2.2,none])
    | none => (true,false,fun _ => none)
  else (true,c && j.isSome,fun _ => if c then j else none)

def out (r : Printed V) : Out V := (r.single,r.rhs,r.ports)

theorem form_ticket (l : Bits t → List (Triple V)) (j : Option V) (x : Fields t b) :
    form ((l x.1)[read x.2.1]?) j x.2.2.1 x.2.2.2 =
      out (printed l j (ticket l j x)) := by
  rcases x with ⟨z,a,p,q⟩
  cases p
  · cases j <;> cases q <;> rfl
  · by_cases h : read a < (l z).length
    · simp only [List.getElem?_eq_getElem h,ticket,h,ite_true,printed,expandKey,dif_pos]
      rfl
    · simp only [List.getElem?_eq_none (le_of_not_gt h),ticket,h,ite_true,ite_false,
        printed,expandKey]
      rfl

def send (f : V → A) (r : Out V) : Out A :=
  (r.1,r.2.1,fun i => (r.2.2 i).map f)

theorem form_send {I T : Type} (f : I → A) (g : T → B) (r : Option (Triple (Var I T L)))
    (j : Option (Var I T L)) (p q : Bool) :
    form (r.map (triple f g)) (j.map (rename f g)) p q =
      send (rename f g) (form r j p q) := by
  cases p
  · cases q <;> cases j <;> rfl
  · cases r with
    | none => rfl
    | some r =>
      refine Prod.ext rfl (Prod.ext rfl ?_)
      funext i
      fin_cases i <;> rfl

abbrev Input (A : Type) (L b : ℕ) :=
  Bool × Short A L × Digits b × Bool × Bool × Option (Var A Bool L)

def compiler (A : Type) [Fintype A] (L b : ℕ) :
    Program (Input A L b) (Out (Var A Bool L)) :=
  letI : Finite (Short A L) := finite_short A L
  .table fun z =>
    let w := emit L z.1 z.2.1.val
    form (w[read z.2.2.1]?) z.2.2.2.2.2 z.2.2.2.1 z.2.2.2.2.1

variable {I : Type} (φ : I ↪ Bus A m) (ψ : Bits m ≃ Bits m) (w : Bits m → List I) (hw : ∀ z, (w z).length ≤ L)
    (j : Option (Var I (Bits m) L))

def lists (L : ℕ) (z : Bits m) := emit L z (w z)

def data (hw : ∀ z, (w z).length ≤ L) (x : Fields m b) : Bus (Input A L b) m :=
  fun k => (ψ x.1 k,⟨(w x.1).map (symbol φ k),by rw [List.length_map];exact hw _⟩,
    x.2.1,x.2.2.1,x.2.2.2,bobName φ ψ.toEmbedding j k)

variable [Fintype A]

theorem compiler_ok (x : Fields m b) (k : Fin m) :
    (compiler A L b).eval m (data φ ψ w j hw x) k =
      send (rename (symbol φ k) (symbol ψ.toEmbedding k))
        (out (printed (lists w L) j (ticket (lists w L) j x))) := by
  change form ((emit L (symbol ψ.toEmbedding k x.1) ((w x.1).map (symbol φ k)))[read x.2.1]?)
    (j.map (rename (symbol φ k) (symbol ψ.toEmbedding k))) x.2.2.1 x.2.2.2 = _
  rw [← emit_ok,List.getElem?_map,form_send,← form_ticket]
  rfl

theorem compiler_run (x : Fields m b) :
    let r := printed (lists w L) j (ticket (lists w L) j x)
    let prog := (compiler A L b).execute m (data φ ψ w j hw x)
    prog.2 = 2*(m+1) ∧
      (∀ k, (Program.contents prog.1 k).1 = r.single ∧
            (Program.contents prog.1 k).2.1 = r.rhs) ∧
      ∀ i, (fun k => (Program.contents prog.1 k).2.2 i) = bobName φ ψ.toEmbedding (r.ports i) := by
  simp only [Program.execute_spec,Program.buffer_eq,compiler_ok φ ψ w hw j]
  exact ⟨rfl,fun _ => ⟨rfl,rfl⟩,fun _ => rfl⟩

end LinearTest.Time.Encode



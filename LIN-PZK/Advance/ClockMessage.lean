import Advance.ClockTape
import Advance.ClockWire

/-!
An occurrence symbol may contain many tracks. This allows the verifier
to render a whole row and the requested column in a single aligned pass.
Only Alice's identifier is sent to Alice and only Bob's port to Bob.
The shape, sign and incidence coins are kept private for grading.
-/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000
namespace LinearTest.Time.Clock
open Parity Names Encode

abbrev AKey (T : Type) (b : ℕ) := (T × Digits b) ⊕ Bool
abbrev Secret := Bool × Bool × Digits 2
abbrev Msg (T V : Type) (b : ℕ) := AKey T b × Option V × Secret

variable {m t b n L : ℕ} {T I A V B : Type}

def alice (g : Bits t ↪ Bus T m) (v : RowKey t b) : Bus (AKey T b) m :=
  fun i => v.map (fun z => (g z.1 i,z.2)) id

theorem alice_injective (hm : 0 < m) (g : Bits t ↪ Bus T m) :
    Function.Injective (alice (b:=b) g) := by
  intro u v h
  have q := congrFun h ⟨0,hm⟩
  cases u with
  | inl u =>
    cases v with
    | inl v =>
      refine congrArg Sum.inl (Prod.ext (g.injective ?_) (congrArg (@Prod.snd T _) (Sum.inl.inj q)))
      exact funext fun i => congrArg (@Prod.fst T (Digits b)) (Sum.inl.inj (congrFun h i))
    | inr v => contradiction
  | inr u =>
    cases v with
    | inl v => contradiction
    | inr v => exact congrArg Sum.inr (Sum.inr.inj q)

def broadcast (φ : I ↪ Bus A m) (g : Bits t ↪ Bus T m)
    (w : Bits t → List I) (j : Option (Var I (Bits t) L))
    (x : Fields t b) (c : Digits 2) : Bus (Msg T (Var A T L) b) m :=
  let k := ticket (lists w L) j x
  let r := printed (lists w L) j k
  fun i => (alice g k i,bobName φ g (r.bob c) i,r.single,r.rhs,c)

def message (q : T) (d : Digits b) (c : Digits 2) (r : Out V) : Msg T V b :=
  (if r.1 then .inr r.2.1 else .inl (q,d),
    r.2.2 (column r.1 c),r.1,r.2.1,c)

theorem ticket_tag (l : Bits t → List (Triple V)) (j : Option V) (x : Fields t b) :
    let r := printed l j (ticket l j x)
    (if r.single then Sum.inr r.rhs else Sum.inl (x.1,x.2.1)) = ticket l j x := by
  rcases x with ⟨z,a,p,q⟩
  cases p
  · cases j <;> cases q <;> rfl
  · by_cases h : read a < (l z).length <;>
      simp [ticket,h,printed,expandKey,display]

theorem message_eq (φ : I ↪ Bus A m) (g : Bits t ↪ Bus T m)
    (w : Bits t → List I) (j : Option (Var I (Bits t) L))
    (x : Fields t b) (c : Digits 2) (i : Fin m) :
    message (g x.1 i) x.2.1 c
      (send (rename (symbol φ i) (symbol g i))
       (out (printed (lists w L) j (ticket (lists w L) j x)))) =
    broadcast φ g w j x c i := by
  refine Prod.ext ?_ rfl
  have he := congrArg (fun k => alice g k i) (ticket_tag (lists w L) j x)
  simp only [message,send,out,broadcast]
  split at he <;> rename_i hh <;> simp only [hh,ite_true,ite_false] <;> exact he

def localRow (L : ℕ) (q : T) (w : List A) (j : Option (Var A T L))
    (a : Digits b × Bool × Bool) (c : Digits 2) :=
  message q a.1 c (form ((emit L q w)[read a.1]?) j a.2.1 a.2.2)

theorem localRow_ok (φ : I ↪ Bus A m) (g : Bits t ↪ Bus T m)
    (w : Bits t → List I) (j : Option (Var I (Bits t) L))
    (x : Fields t b) (c : Digits 2) (i : Fin m) :
    localRow L (symbol g i x.1) ((w x.1).map (symbol φ i))
        (j.map (rename (symbol φ i) (symbol g i))) x.2 c =
      broadcast φ g w j x c i := by
  rw [localRow,← emit_ok,List.getElem?_map,form_send]
  change message _ _ _ (send _ (form ((lists w L x.1)[read x.2.1]?) j _ _)) = _
  rw [form_ticket]
  exact message_eq _ _ _ _ _ _ _

def mask (single : Bool) (a : Digits 4) : Digits 4 :=
  if single then pad (fun i : Fin 1 => a ⟨i.val,by omega⟩) else a

def accepts (r : Secret) (a : Digits 4) (d : Bool) :=
  grade r.1 r.2.1 r.2.2 (mask r.1 a) d

def gradeTable : Program (Secret × Digits 4 × Bool) Bool :=
  .table fun z => accepts z.1 z.2.1 z.2.2

theorem gradeTable_run (r : Secret) (a : Digits 4) (d : Bool) :
    let y := gradeTable.execute 1 (fun _ => (r,a,d))
    Program.contents y.1 0 = accepts r a d ∧ y.2 = 4 := by
  simp only [Program.execute_spec,Program.buffer_eq]
  exact ⟨rfl,rfl⟩

end LinearTest.Time.Clock

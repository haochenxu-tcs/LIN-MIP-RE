import PhysicalInputs
import Arithmetic
import PhysicalPrefix
import Realize

/-! Prepare the interface bank at an arbitrary physical clock length
at least as large as the requested random and index prefixes. -/
noncomputable section
namespace Bridge
open Fast
open LinearTest.PolyStack (Input budget lowBits)
set_option maxHeartbeats 1000000
set_option Elab.async false

namespace Driver
variable (C D : ℕ)

def expanded : Env where
  X := {u : Input × ℕ // budget C D u.1.1 ≤ u.2}
  word y := y.val.1.1
  input := fun g =>
    SameArg g (fun y => lowBits (budget C D y.val.1.1) y.val.1.2.1) ∨
    SameArg g (fun y => lowBits (budget C D y.val.1.1) y.val.1.2.2)

def initial (u : Input) (m : ℕ) (i : Fin 3) : Word :=
  if i.val = 0 then u.1 else if i.val = 1 then lowBits m u.2.1 else lowBits m u.2.2

def bank (y : (expanded C D).X) := initial y.val.1 y.val.2

def width (y : (expanded C D).X) := budget C D y.val.1.1

theorem smallWidth : Small (expanded C D) (width C D) :=
  ⟨C,D,fun _ => le_rfl⟩

theorem prefix_low {n m : ℕ} (h : n ≤ m) (u : ℕ) :
    (lowBits m u).take n = lowBits n u := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left h]
  · intro i hi hj
    simp [lowBits]

theorem inputWord : Realizes (expanded C D) (bank C D) (expanded C D).word :=
  Realizes.arg (0 : Fin 3) (s := bank C D) ⟨1,1,fun x => by
    change x.val.1.1.length ≤ 1*(x.val.1.1.length+1)^1
    simp⟩

/-- This computation depends only on the first stack. It has no access
to either integer operand. -/
theorem counter : Realizes (expanded C D) (bank C D) (fun x => unary (width C D x)) := by
  let d : Env := ⟨(expanded C D).X,(expanded C D).word,fun _ => False⟩
  have t : N d (fun x => (d.word x).length + 1) := (W.read d).unaryLen.bin.add (.const 1)
  have u : N d (width C D) :=
    (N.const C).mul (t.pow (.const D) (.const D))
  have w : U d (width C D) := u.unary ⟨C,D,fun _ => le_rfl⟩
  have a : Realizes d (bank C D) d.word :=
    (inputWord C D).pull (d := d) id (fun _ => rfl)
  exact (w.realize a (fun _ h => False.elim h)).pull id (fun _ => rfl)

theorem operands (g : (expanded C D).X → Word) (h : (expanded C D).input g) :
    Realizes (expanded C D) (bank C D) g := by
  rcases h with h|h
  · have he : g = fun y => (bank C D y 1).take (width C D y) := by
      funext y
      exact (eq_of_heq (h y)).trans (prefix_low y.property _).symm
    rw [he]
    exact Realizes.readPrefix 1 (counter C D) (fun y =>
      y.property.trans_eq (LinearTest.PolyStack.lowBits_length _ _).symm)
  · have he : g = fun y => (bank C D y 2).take (width C D y) := by
      funext y
      exact (eq_of_heq (h y)).trans (prefix_low y.property _).symm
    rw [he]
    exact Realizes.readPrefix 2 (counter C D) (fun y =>
      y.property.trans_eq (LinearTest.PolyStack.lowBits_length _ _).symm)

theorem prepare {f : Input → Word} (h : W (inputs C D) f) :
    Realizes (expanded C D) (bank C D) (fun y => f y.val.1) := by
  have hw : W (expanded C D) (fun y => f y.val.1) := by
    apply h.pull (d := expanded C D) (fun y => y.val.1) (fun _ => rfl)
    rintro g (hg | hg)
    · exact Or.inl fun y => hg y.val.1
    · exact Or.inr fun y => hg y.val.1
  exact hw.realize (inputWord C D) (operands C D)

end Driver
end Bridge

import StrictCore
import ListOps

noncomputable section
namespace Strict
open Fast (Env Small SameArg)
open Bridge (Word W U B N Space cycle unary)
open Bridge.Lists
open Code (enc)
open scoped Classical BigOperators
set_option maxHeartbeats 800000
set_option Elab.async false

variable {e d : Env} {A : Type} [Code A] {n : e.X → ℕ}

theorem givesIdx {p : d.X → e.X} (hi : Gives e d p) (hb : Small d (n ∘ p))
    (v : d.X → ℕ → Word) :
    Gives (idx e n) (cycle d (n ∘ p) v) (fun y => ⟨p y.1,y.2⟩) := by
  rintro g (⟨a,ha,rfl⟩|h)
  · exact (hi a ha).up _ _
  · exact (U.bin (W.index d _ v hb)).congr fun y =>
      (eq_of_heq (h ⟨p y.1,y.2⟩)).symm

namespace PT

theorem add {f g : e.X → ℕ} (h : PT e f) (k : PT e g) :
    PT e (fun x => f x + g x) :=
  fun d p w i => N.add (a:=f ∘ p) (b:=g ∘ p) (h d p w i) (k d p w i)

theorem mul {f g : e.X → ℕ} (h : PT e f) (k : PT e g) :
    PT e (fun x => f x * g x) :=
  fun d p w i => N.mul (a:=f ∘ p) (b:=g ∘ p) (h d p w i) (k d p w i)

theorem div {f g : e.X → ℕ} (h : PT e f) (k : PT e g) :
    PT e (fun x => f x / g x) :=
  fun d p w i => N.div (a:=f ∘ p) (b:=g ∘ p) (h d p w i) (k d p w i)

theorem mod {f g : e.X → ℕ} (h : PT e f) (k : PT e g) :
    PT e (fun x => f x % g x) :=
  fun d p w i => N.mod (a:=f ∘ p) (b:=g ∘ p) (h d p w i) (k d p w i)

theorem sub {f g : e.X → ℕ} (h : PT e f) (k : PT e g) :
    PT e (fun x => f x - g x) :=
  fun d p w i => N.sub (a:=f ∘ p) (b:=g ∘ p) (h d p w i) (k d p w i)

theorem lt {f g : e.X → ℕ} (h : PT e f) (k : PT e g) :
    PT e (fun x => decide (f x < g x)) :=
  fun d p w i => N.lt (a:=f ∘ p) (b:=g ∘ p) (h d p w i) (k d p w i)

theorem eq {f g : e.X → ℕ} (h : PT e f) (k : PT e g) :
    PT e (fun x => decide (f x = g x)) :=
  fun d p w i => N.eq (a:=f ∘ p) (b:=g ∘ p) (h d p w i) (k d p w i)

theorem testBit {f g : e.X → ℕ} (h : PT e f) (k : PT e g) :
    PT e (fun x => (f x).testBit (g x)) :=
  fun d p w i => N.testBit (a:=f ∘ p) (b:=g ∘ p) (h d p w i) (k d p w i)

theorem pow {f g : e.X → ℕ} (h : PT e f) (k : PT e g) (s : Small e g) :
    PT e (fun x => f x ^ g x) :=
  fun d p w i => N.pow (a:=f ∘ p) (b:=g ∘ p) (h d p w i) (k d p w i) (smallSub w s)

theorem len {v : e.X → List A} (h : PT e v) : PT e (fun x => (v x).length) :=
  fun d p w i => U.bin (W.listLen (l:=v ∘ p) (E:=enc) (h d p w i))

theorem atFin {v : e.X → List A} (h : PT e v) {j : e.X → ℕ}
    (k : PT e j) (l : ∀ x, j x < (v x).length) : PT e (fun x => (v x)[j x]'(l x)) := by
  intro d p w i
  have t : W d (fun x => encode enc (v (p x))) := h d p w i
  have b : Small d (j ∘ p) := (unarySmall t.listLen).below fun _ => (l _).le
  exact t.listGet (N.unary (a:=j ∘ p) (k d p w i) b) (fun _ => l _)

theorem ofFn {v : ∀ x, Fin (n x) → A}
    (h : PT e (fun x => List.ofFn (v x))) {i : ∀ x, Fin (n x)}
    (hi : PT e (fun x => (i x).val)) : PT e (fun x => v x (i x)) :=
  (h.atFin hi (fun x => by simp)).congr fun _ => by simp

theorem lengthOf {v : ∀ x, Fin (n x) → A}
    (h : PT e (fun x => List.ofFn (v x))) : PT e n :=
  h.len.congr fun _ => List.length_ofFn

theorem binary {v : e.X → List Bool} (h : PT e v) :
    PT e (fun x => (BitVec.ofBoolListLE (v x)).toNat) :=
  fun d p w i => (W.unbox (f:=v ∘ p) (h d p w i)).binary

theorem equal [DecidableEq A] {f g : e.X → List A}
    (h : PT e f) (k : PT e g) : PT e (fun x => decide (f x = g x)) :=
  fun d p w i => W.sameCode (a:=f ∘ p) (b:=g ∘ p) Code.inj (h d p w i) (k d p w i)

theorem countTrue {f : e.X → List Bool} (h : PT e f) : PT e (fun x => (f x).count true) :=
  fun d p w i => U.bin (W.count (xs:=f ∘ p) (a:=fun _ => true) Code.inj
    (h d p w i) (.const _))

theorem findBool {f : e.X → List Bool} (h : PT e f) : PT e (fun x => (f x).idxOf true) :=
  fun d p w i => U.bin (W.unbox (f:=f ∘ p) (h d p w i)).firstTrue

theorem tabulate (n : e.X → ℕ) {f : ∀ x, Fin (n x) → A}
    (hn : PT e n) (hb : Small e n) (h : PT (idx e n) (fun y => f y.1 y.2)) :
    PT e (fun x => List.ofFn (f x)) := by
  intro d p w i
  have b := smallSub w hb
  apply W.tabulate (E:=enc) (n:=n ∘ p) (f:=fun x => f (p x))
    (N.unary (a:=n ∘ p) (hn d p w i) b)
  exact fun v => h (cycle d (n ∘ p) v) (fun y => ⟨p y.1,y.2⟩) (fun y => w _) (givesIdx i b v)


end PT
end Strict

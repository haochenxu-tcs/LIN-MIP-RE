import PZK

/-! First order programming with polynomially bounded loops. -/
noncomputable section
namespace Fast
open LinearTest
open scoped Classical BigOperators

/-- An argument is identified by its value on every state. In particular, the
name of a hidden component of the state cannot be used as input. -/
def SameArg {X A B : Type} (g : X → A) (f : X → B) : Prop :=
  ∀ x, HEq (g x) (f x)

theorem SameArg.rfl {X A : Type} {f : X → A} : SameArg f f :=
  fun _ => HEq.rfl

structure Env where
  X : Type
  word : X → PZK.Word
  input : {A : Type} → (X → A) → Prop

def Env.idx (e : Env) (n : e.X → ℕ) : Env where
  X := Σ x, Fin (n x)
  word y := e.word y.1
  input := fun {A} g =>
    (∃ f : e.X → A, e.input f ∧ g = fun y => f y.1) ∨
    SameArg g (fun y : Σ x, Fin (n x) => y.2.val)

def Env.restrict (e : Env) (p : e.X → Prop) : Env where
  X := {x // p x}
  word y := e.word y.1
  input := fun {A} g => ∃ f : e.X → A, e.input f ∧ g = fun y => f y.1

def Env.extend (e : Env) {A : Type} (f : e.X → A) : Env where
  X := e.X
  word := e.word
  input := fun g => e.input g ∨ SameArg g f

def Small (e : Env) (f : e.X → ℕ) : Prop :=
  ∃ a b : ℕ, ∀ x, f x ≤ a * ((e.word x).length+1)^b

namespace Small
variable {e : Env} {f g : e.X → ℕ}

theorem const (a : ℕ) : Small e (fun _ => a) := ⟨a,0,by simp⟩

theorem below (h : Small e f) (l : ∀ x, g x ≤ f x) : Small e g := by
  obtain ⟨a,b,h⟩ := h
  exact ⟨a,b,fun x => (l x).trans (h x)⟩

theorem add (h : Small e f) (k : Small e g) : Small e (fun x => f x + g x) := by
  obtain ⟨a,b,h⟩ := h
  obtain ⟨c,d,k⟩ := k
  refine ⟨a+c,b+d,fun x => ?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add ((h x).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
    (Nat.succ_pos _) (Nat.le_add_right _ _)))) ((k x).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_left _ _))))

theorem mul (h : Small e f) (k : Small e g) : Small e (fun x => f x * g x) := by
  obtain ⟨a,b,h⟩ := h
  obtain ⟨c,d,k⟩ := k
  refine ⟨a*c,b+d,fun x => ?_⟩
  rw [pow_add, mul_mul_mul_comm a c]
  exact Nat.mul_le_mul (h x) (k x)

theorem pow (h : Small e f) (k : ℕ) : Small e (fun x => f x ^ k) := by
  obtain ⟨a,b,h⟩ := h
  refine ⟨a^k,b*k,fun x => ?_⟩
  rw [pow_mul, ← mul_pow]
  exact Nat.pow_le_pow_left (h x) _

theorem up (h : Small e f) (n : e.X → ℕ) :
    Small (e.idx n) (fun y => f y.1) := by
  obtain ⟨a,b,h⟩ := h
  exact ⟨a,b,fun y => h y.1⟩

theorem index {n : e.X → ℕ} (h : Small e n) :
    Small (e.idx n) (fun y => y.2.val) :=
  (h.up n).below (fun y => y.2.isLt.le)

theorem of_word {v : PZK.Word → ℕ} (hv : PZK.Binary.Bounded v) :
    Small e (fun x => v (e.word x)) := by
  obtain ⟨a,b,h⟩ := hv
  exact ⟨a,b,fun x => h _⟩
end Small

def Env.past (e : Env) (n : e.X → ℕ) {I : Type}
    (v : ∀ x, Fin (n x) → I → ℕ) : Env :=
  (e.idx n).extend (fun y =>
    List.ofFn (fun j : Fin y.2.val => v y.1 (Fin.castLE y.2.isLt.le j)))

inductive PT : (e : Env) → {A : Type} → (e.X → A) → Prop where
  | arg {e : Env} {A : Type} {f : e.X → A} (h : e.input f) : PT e f
  | const {e : Env} {A : Type} (a : A) : PT e (fun _ => a)
  | pull {e d : Env} {A : Type} {f : e.X → A} (h : PT e f) (p : d.X → e.X)
      (hw : ∀ y, e.word (p y) = d.word y)
      (hi : ∀ {B : Type} (g : e.X → B), e.input g → d.input (fun y => g (p y))) :
      PT d (fun y => f (p y))
  | stack {e : Env} {f : PZK.Word → ℕ → ℕ → List ℕ} (h : PolyStack.Computes f) :
      PT e (fun x => f (e.word x) 0 0)
  | num {e : Env} {f : e.X → List ℕ} (h : PT e f) : PT e (fun x => PZK.stackNumber (f x))
  | len {e : Env} {A : Type} {f : e.X → List A} (h : PT e f) :
      PT e (fun x => (f x).length)
  | table {e : Env} {A B : Type} [Finite A] {f : e.X → A} (h : PT e f) (F : A → B) :
      PT e (fun x => F (f x))
  | pair {e : Env} {A B : Type} {f : e.X → A} {g : e.X → B} (h : PT e f) (k : PT e g) :
      PT e (fun x => (f x,g x))
  | tuple {e : Env} {I A : Type} [Finite I] {f : e.X → I → A}
      (h : ∀ i, PT e (fun x => f x i)) : PT e f
  | get {e : Env} {I A : Type} [Finite I] {f : e.X → I → A} (h : PT e f) (i : I) :
      PT e (fun x => f x i)
  | select {e : Env} {A : Type} {c : e.X → Bool} (h : PT e c) {f g : e.X → A}
      (hf : PT e f) (hg : PT e g) : PT e (fun x => if c x then f x else g x)
  | split {e : Env} {A : Type} {p : e.X → Prop} [∀ x, Decidable (p x)] {f : e.X → A}
      (h : PT e (fun x => decide (p x)))
      (ht : PT (e.restrict p) (fun y => f y.1))
      (hf : PT (e.restrict (fun x => ¬p x)) (fun y => f y.1)) : PT e f
  | casesOnKey {e : Env} {A I : Type} [Finite I] {f : e.X → A} {k : e.X → I}
      (h : PT e k) (hs : ∀ i, PT (e.restrict (fun x => k x = i)) (fun y => f y.1)) : PT e f
  | add {e : Env} {f g : e.X → ℕ} (h : PT e f) (k : PT e g) : PT e (fun x => f x + g x)
  | mul {e : Env} {f g : e.X → ℕ} (h : PT e f) (k : PT e g) : PT e (fun x => f x * g x)
  | mod {e : Env} {f g : e.X → ℕ} (h : PT e f) (k : PT e g) : PT e (fun x => f x % g x)
  | div {e : Env} {f g : e.X → ℕ} (h : PT e f) (k : PT e g) : PT e (fun x => f x / g x)
  | sub {e : Env} {f g : e.X → ℕ} (h : PT e f) (k : PT e g) : PT e (fun x => f x - g x)
  | lt {e : Env} {f g : e.X → ℕ} (h : PT e f) (k : PT e g) : PT e (fun x => decide (f x < g x))
  | eq {e : Env} {f g : e.X → ℕ} (h : PT e f) (k : PT e g) : PT e (fun x => decide (f x = g x))
  | testBit {e : Env} {f g : e.X → ℕ} (h : PT e f) (k : PT e g) : PT e (fun x => (f x).testBit (g x))
  | pow {e : Env} {f g : e.X → ℕ} (h : PT e f) (k : PT e g) (hb : Small e g) : PT e (fun x => f x ^ g x)

  | tabulate {e : Env} {A : Type} (n : e.X → ℕ) {f : ∀ x, Fin (n x) → A}
      (hn : PT e n) (hb : Small e n)
      (h : PT (e.idx n) (fun y => f y.1 y.2)) : PT e (fun x => List.ofFn (f x))
  | atFin {e : Env} {A : Type} {v : e.X → List A} (h : PT e v) {j : e.X → ℕ}
      (k : PT e j) (l : ∀ x, j x < (v x).length) : PT e (fun x => (v x)[j x]'(l x))
  | sum {e : Env} {v : e.X → List ℕ} (h : PT e v) : PT e (fun x => (v x).sum)
  | binary {e : Env} {v : e.X → List Bool} (h : PT e v) :
      PT e (fun x => (BitVec.ofBoolListLE (v x)).toNat)
  | equal {e : Env} {A : Type} [Finite A] [DecidableEq A] {f g : e.X → List A}
      (h : PT e f) (k : PT e g) : PT e (fun x => decide (f x = g x))
  | bitsList {e : Env} {A : Type} [Finite A] [DecidableEq A] {f : e.X → List (List A)}
      (h : PT e f) : PT e (fun x => PZK.ResampleList.bits (f x))
  | resample {e : Env} {A : Type} [Finite A] [DecidableEq A] {f : e.X → List (List A)}
      (h : PT e f) {d : e.X → List A} {i : e.X → ℕ} (hd : PT e d) (hi : PT e i) :
      PT e (fun x => PZK.ResampleList.lookup (f x) (d x) (i x))
  | columns {e : Env} {A B : Type} [Finite A] [Finite B] (p : Time.Program A B)
      {n : e.X → ℕ} {f : ∀ x, Fin (n x) → A}
      (h : PT e (fun x => List.ofFn (f x))) :
      PT e (fun x => List.ofFn (p.eval (n x) (f x)))
  | prefix {e : Env} {I : Type} [Finite I] (n : e.X → ℕ) {v : ∀ x, Fin (n x) → I → ℕ}
      (hn : PT e n) (hb : Small e n)
      (hw : ∃ a b : ℕ, ∀ x i j, (v x i j).size ≤ a * ((e.word x).length+1)^b)
      (h : PT (e.past n v) (fun y => v y.1 y.2)) :
      PT e (fun x => List.ofFn (v x))
  | greatest {e : Env} {n : e.X → ℕ} {p : e.X → ℕ → Prop} [∀ x, DecidablePred (p x)]
      (h : PT e n) (b : Small e n)
      (k : PT (e.idx (fun x => n x+1)) (fun y => decide (p y.1 y.2.val))) :
      PT e (fun x => Nat.findGreatest (p x) (n x))
  | sumRange {e : Env} {n : e.X → ℕ} {f : e.X → ℕ → ℕ}
      (h : PT e n) (b : Small e n) (k : PT (e.idx n) (fun y => f y.1 y.2.val)) :
      PT e (fun x => ∑ i ∈ Finset.range (n x), f x i)
  | pairNat {e : Env} {f g : e.X → ℕ} (h : PT e f) (k : PT e g) :
      PT e (fun x => Nat.pair (f x) (g x))
  | unpairL {e : Env} {f : e.X → ℕ} (h : PT e f) : PT e (fun x => (Nat.unpair (f x)).1)
  | unpairR {e : Env} {f : e.X → ℕ} (h : PT e f) : PT e (fun x => (Nat.unpair (f x)).2)
  | countTrue {e : Env} {f : e.X → List Bool} (h : PT e f) : PT e (fun x => (f x).count true)
  | findBool {e : Env} {f : e.X → List Bool} (h : PT e f) : PT e (fun x => (f x).idxOf true)

namespace PT
variable {e : Env} {A : Type} {f g : e.X → A}

theorem congr (h : PT e f) (p : ∀ x, f x = g x) : PT e g :=
  funext p ▸ h

theorem up (h : PT e f) (n : e.X → ℕ) : PT (e.idx n) (fun y => f y.1) :=
  h.pull (d := e.idx n) (fun y => y.1) (fun _ => rfl) (fun g hg => Or.inl ⟨g,hg,rfl⟩)

theorem cut (h : PT e f) (p : e.X → Prop) : PT (e.restrict p) (fun y => f y.1) :=
  h.pull (d := e.restrict p) (fun y => y.1) (fun _ => rfl) (fun g hg => ⟨g,hg,rfl⟩)

theorem index (e : Env) (n : e.X → ℕ) : PT (e.idx n) (fun y => y.2.val) :=
  .arg (Or.inr SameArg.rfl)

theorem ofFn {n : e.X → ℕ} {v : ∀ x, Fin (n x) → A}
    (h : PT e (fun x => List.ofFn (v x))) {i : ∀ x, Fin (n x)}
    (hi : PT e (fun x => (i x).val)) : PT e (fun x => v x (i x)) := by
  apply (h.atFin hi (fun x => by simp)).congr
  intro x
  simp

theorem lengthOf {n : e.X → ℕ} {v : ∀ x, Fin (n x) → A}
    (h : PT e (fun x => List.ofFn (v x))) : PT e n :=
  h.len.congr fun _ => List.length_ofFn
end PT
end Fast

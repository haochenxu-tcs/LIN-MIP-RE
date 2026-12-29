import ListTables
import Arithmetic

/-! Typed registers with substitution of computed words for inputs. -/
noncomputable section
namespace Strict
open Fast (Env Small SameArg)
open Bridge (Word W U B N Space cycle unary)
open Bridge.Lists
open scoped Classical
set_option maxHeartbeats 800000
set_option Elab.async false

class Code (A : Type) where
  enc : A → Word
  inj : Function.Injective enc

export Code (enc)

instance : Code ℕ := ⟨Nat.bits,fun {a b} h => by
  simpa only [PZK.Binary.val_bits] using congrArg PZK.Binary.val h⟩
instance : Code Bool := ⟨fun b => [b],by intro u v; simp⟩
instance {A : Type} [Code A] : Code (List A) := ⟨encode enc, injective _ Code.inj⟩
instance {A D : Type} [Code A] [Code D] : Code (A × D) where
  enc p := item (enc p.1) ++ item (enc p.2)
  inj := by
    intro a b h
    obtain ⟨h1,h2⟩ := split_item h
    have h3 := (split_item (p:=[]) (q:=[]) (congrArg (· ++ []) h2)).1
    exact Prod.ext (Code.inj h1) (Code.inj h3)

def enum (I : Type) [Finite I] : List I :=
  letI := Fintype.ofFinite I
  Finset.univ.toList

theorem mem_enum {I : Type} [Finite I] (i : I) : i ∈ enum I := by
  letI := Fintype.ofFinite I
  simp [enum]

instance {I A : Type} [Finite I] [Code A] : Code (I → A) where
  enc f := encode enc ((enum I).map f)
  inj := by
    intro f g h
    have hx := injective _ Code.inj h
    exact funext fun i => List.map_inj_left.mp hx i (mem_enum i)

instance (priority := 10) finiteCode {A : Type} [Finite A] : Code A :=
  letI := Fintype.ofFinite A
  ⟨fun a => enc (Fintype.equivFin A a).val,fun {_ _} h =>
    (Fintype.equivFin A).injective (Fin.ext (Code.inj h))⟩

def idx (e : Env) (n : e.X → ℕ) : Env where
  X := Σ x, Fin (n x)
  word y := e.word y.1
  input := fun {A} g =>
    (∃ f : e.X → A, e.input f ∧ g = fun y => f y.1) ∨
    SameArg g (fun y : Σ x, Fin (n x) => enc y.2.val)

def past (e : Env) (n : e.X → ℕ) {I : Type} [Finite I]
    (v : ∀ x, Fin (n x) → I → ℕ) : Env :=
  (idx e n).extend (fun y =>
    enc (List.ofFn (fun j : Fin y.2.val => v y.1 (Fin.castLE y.2.isLt.le j))))

def Gives (e d : Env) (p : d.X → e.X) : Prop :=
  ∀ g : e.X → Word, e.input g → W d (fun y => g (p y))

def PT (e : Env) {A : Type} [Code A] (f : e.X → A) : Prop :=
  ∀ (d : Env) (p : d.X → e.X), (∀ y, e.word (p y) = d.word y) →
    Gives e d p → W d (fun y => enc (f (p y)))

variable {e d : Env} {A D I : Type} [Code A] [Code D] {f g : e.X → A}

theorem smallSub {p : d.X → e.X} (hw : ∀ y, e.word (p y) = d.word y)
    {n : e.X → ℕ} (h : Small e n) : Small d (fun y => n (p y)) := by
  obtain ⟨a,b,h⟩ := h
  exact ⟨a,b,fun y => by rw [← hw]; exact h _⟩

namespace PT

theorem arg (h : e.input (fun x => enc (f x))) : PT e f :=
  fun _ _ _ hi => hi _ h

theorem const (a : A) : PT e (fun _ => a) := fun _ _ _ _ => W.const _

theorem congr (h : PT e f) (p : ∀ x, f x = g x) : PT e g := funext p ▸ h

theorem pull (h : PT e f) (p : d.X → e.X)
    (hw : ∀ y, e.word (p y) = d.word y)
    (hi : ∀ g : e.X → Word, e.input g → d.input (fun y => g (p y))) :
    PT d (fun y => f (p y)) :=
  fun t q w k => h t (p ∘ q) (fun y => (hw (q y)).trans (w y)) (fun g hg => k _ (hi g hg))

theorem up (h : PT e f) (n : e.X → ℕ) : PT (idx e n) (fun y => f y.1) :=
  h.pull (d := idx e n) (fun y => y.1) (fun _ => rfl) (fun g hg => Or.inl ⟨g,hg,rfl⟩)

theorem cut (h : PT e f) (p : e.X → Prop) : PT (e.restrict p) (fun y => f y.1) :=
  h.pull (d := e.restrict p) (fun y => y.1) (fun _ => rfl) (fun g hg => ⟨g,hg,rfl⟩)

theorem index (e : Env) (n : e.X → ℕ) : PT (idx e n) (fun y => y.2.val) :=
  .arg (Or.inr SameArg.rfl)

theorem pair {g : e.X → D} (h : PT e f) (k : PT e g) : PT e (fun x => (f x, g x)) :=
  fun d p w i => (h d p w i).frame.append (k d p w i).frame

theorem table [Finite A] (h : PT e f) (F : A → D) : PT e (fun x => F (f x)) :=
  fun d p w i => W.recode (a:=fun x => f (p x)) Code.inj (h d p w i) (enc ∘ F)

theorem tuple [Finite I] {f : e.X → I → A}
    (h : ∀ i, PT e (fun x => f x i)) : PT e f := by
  intro d p w k
  change W d (fun y => encode enc ((enum I).map (f (p y))))
  generalize enum I = l
  induction l with
  | nil => exact W.const []
  | cons a l ih => exact (h a d p w k).frame.append ih

theorem get [Finite I] {f : e.X → I → A} (h : PT e f) (i : I) :
    PT e (fun x => f x i) := by
  intro d p w k
  obtain ⟨j,hj⟩ := List.get_of_mem (mem_enum i)
  have hl : W d (fun y => encode enc ((enum I).map (f (p y)))) := h d p w k
  apply (hl.listGet (n:=fun _ => j.val) (.const _) (fun _ => by simp)).congr
  intro y
  rw [List.getElem_map]
  exact congrArg (enc ∘ f (p y)) hj

theorem select {c : e.X → Bool} (h : PT e c) (hf : PT e f) (hg : PT e g) :
    PT e (fun x => if c x then f x else g x) := by
  intro d p w i
  apply (W.chooseBit (c:=fun y => c (p y)) (h d p w i) (hf d p w i) (hg d p w i)).congr
  intro y
  simp only [apply_ite enc]

theorem split {p : e.X → Prop} [∀ x, Decidable (p x)]
    (h : PT e (fun x => decide (p x)))
    (ht : PT (e.restrict p) (fun y => f y.1))
    (hf : PT (e.restrict (fun x => ¬p x)) (fun y => f y.1)) : PT e f := by
  intro d q w i
  apply W.split (p:=fun y => p (q y)) (h d q w i)
  · refine ht (d.restrict fun y => p (q y)) (fun y => ⟨q y.1,y.2⟩) (fun y => w _) ?_
    rintro g ⟨a,ha,rfl⟩
    exact (i a ha).cut _
  · refine hf (d.restrict fun y => ¬p (q y)) (fun y => ⟨q y.1,y.2⟩) (fun y => w _) ?_
    rintro g ⟨a,ha,rfl⟩
    exact (i a ha).cut _

theorem casesOnKey [Finite I] [Code I] {k : e.X → I} (h : PT e k)
    (hs : ∀ i, PT (e.restrict (fun x => k x = i)) (fun y => f y.1)) : PT e f := by
  intro d q w i
  apply W.casesKey (a:=fun y => k (q y)) Code.inj (h d q w i)
  intro j
  refine hs j (d.restrict fun y => k (q y) = j) (fun y => ⟨q y.1,y.2⟩) (fun y => w _) ?_
  rintro g ⟨a,ha,rfl⟩
  exact (i a ha).cut _

end PT
end Strict

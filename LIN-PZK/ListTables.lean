import Lists

/-! Word comparison, finite branching and concatenation of computed lists. -/
noncomputable section
namespace Bridge
open Fast
open scoped Classical
set_option maxHeartbeats 600000
set_option Elab.async false

namespace Lists

def diffStep (_ : Unit) (a b : Option Bool) : Unit × Option Bool :=
  ((),if a = b then none else some true)

theorem mismatch (u v : Word) : zipScan () diffStep u v = [] ↔ u = v := by
  induction u generalizing v with
  | nil => cases v <;> simp [zipScan,diffStep]
  | cons a u ih =>
    cases v with
    | nil => simp [zipScan,diffStep]
    | cons b v =>
      by_cases he : a = b
      · subst b; simp [zipScan,diffStep,ih]
      · simp [zipScan,diffStep,he]

def nilStep (_ : Unit) (a b : Option Bool) : Unit × Option Bool :=
  ((),if b.isSome then some a.isNone else none)

theorem nil_ignore (u : Word) : zipScan () nilStep u [] = [] := by
  induction u with
  | nil => simp [zipScan]
  | cons a u h => simp [zipScan,nilStep,h]

theorem nil_test (u : Word) : zipScan () nilStep u [false] = [decide (u = [])] := by
  cases u <;> simp [zipScan,nilStep,nil_ignore]

def eraseStep (skip : Bool) (a _ : Option Bool) : Bool × Option Bool :=
  if skip then (false,a) else (a.getD false,none)

theorem erase_item (u v : Word) :
    zipScan false eraseStep (item u ++ v) [] = u ++ zipScan false eraseStep v [] := by
  induction u with
  | nil => simp [zipScan,eraseStep]
  | cons a u h => simp [zipScan,eraseStep,h]

theorem erase_encode {A : Type} (E : A → Word) (xs : List A) :
    zipScan false eraseStep (encode E xs) [] = xs.flatMap E := by
  induction xs with
  | nil => simp [zipScan]
  | cons a xs ih =>
    rw [encode_cons,erase_item,ih,List.flatMap_cons]

theorem flatten_encode {A : Type} (E : A → Word) (xs : List (List A)) :
    xs.flatMap (encode E) = encode E xs.flatten := by
  induction xs with
  | nil => simp
  | cons a xs h => simp [h]

end Lists

namespace W
open Lists

variable {e : Env} {A : Type} {E : A → Word} {f g : e.X → Word}

theorem emptyTest (h : W e f) : B e (fun x => decide (f x = [])) :=
  (h.scan (.const [false]) () nilStep).congr fun _ => nil_test _

theorem same (h : W e f) (k : W e g) : B e (fun x => decide (f x = g x)) :=
  (h.scan k () diffStep).emptyTest.congr fun _ =>
    congrArg (fun b => [b]) (decide_eq_decide.mpr (mismatch _ _))

theorem sameCode [DecidableEq A] (he : Function.Injective E)
    {a b : e.X → A} (h : W e (fun x => E (a x))) (k : W e (fun x => E (b x))) :
    B e (fun x => decide (a x = b x)) :=
  (h.same k).congr fun _ => congrArg (fun z => [z]) (decide_eq_decide.mpr he.eq_iff)

private theorem casesSet [DecidableEq A] (he : Function.Injective E) (s : Finset A) :
    ∀ (e : Env) (a : e.X → A) (f : e.X → Word), W e (fun x => E (a x)) →
      (∀ i, W (e.restrict (fun x => a x = i)) (fun y => f y.1)) →
      (∀ x, a x ∈ s) → W e f := by
  induction s using Finset.induction_on with
  | empty =>
    intro e a f _ _ hs
    exact (W.const []).congr (fun x => by have ht := hs x; simp at ht)
  | @insert i s _ ih =>
    intro e a f ha hf hs
    let p := fun x => a x = i
    let q := fun x => ¬p x
    apply W.split (p:=p) (ha.sameCode (b:=fun _ => i) he (.const (E i))) (hf i)
    apply ih (e.restrict q) (fun y => a y.1) _ (ha.cut q)
    · intro j
      let d := (e.restrict q).restrict (fun y => a y.1 = j)
      exact (hf j).pull (d:=d) (fun y => ⟨y.1.1,y.2⟩) (fun _ => rfl) (by
        rintro g ⟨g,hg,rfl⟩
        exact ⟨_,⟨g,hg,rfl⟩,rfl⟩)
    · intro y
      exact (Finset.mem_insert.mp (hs y.1)).resolve_left y.2

theorem casesKey [Finite A] (he : Function.Injective E)
    {a : e.X → A} (h : W e (fun x => E (a x)))
    (hf : ∀ i, W (e.restrict (fun x => a x = i)) (fun y => f y.1)) : W e f := by
  letI := Fintype.ofFinite A
  exact casesSet he Finset.univ e a f h hf (fun _ => Finset.mem_univ _)

theorem recode [Finite A] (he : Function.Injective E)
    {a : e.X → A} (h : W e (fun x => E (a x))) (F : A → Word) :
    W e (fun x => F (a x)) :=
  h.casesKey he (fun i => (W.const (F i)).congr fun y => congrArg F y.2.symm)

theorem joinList {xs : e.X → List A} (h : W e (fun x => encode E (xs x))) :
    W e (fun x => (xs x).flatMap E) :=
  (h.scan (.const []) false eraseStep).congr fun _ => erase_encode _ _

theorem flatten {xs : e.X → List (List A)} (h : W e (fun x => encode (encode E) (xs x))) :
    W e (fun x => encode E (xs x).flatten) :=
  h.joinList.congr fun _ => flatten_encode _ _

theorem unbox (h : W e (fun x => encode (fun b : Bool => [b]) (f x))) : W e f :=
  h.joinList.congr fun x => by induction f x <;> simp_all

theorem box (h : W e f) : W e (fun x => encode (fun b : Bool => [b]) (f x)) := by
  apply W.toList h.wordLen
  intro z
  exact (h.up _ z).bitAt (index _ _ z h.small) (fun y => y.2.isLt)

end W
end Bridge

import Stacks

/-! The interface stack named none receives the result. All named arguments
remain available after a call. Fresh stack frames support local bindings. -/
noncomputable section
namespace Bridge
open Fast
open scoped Classical
set_option maxHeartbeats 750000
set_option Elab.async false

variable {e d : Env} {I J : Type} {s t : e.X → I → Word} {f g : e.X → Word}

@[simp] theorem put_none (a : Word) (r : I → Word) : put a r none = a := rfl
@[simp] theorem put_some (a : Word) (r : I → Word) (i : I) : put a r (some i) = r i := rfl

theorem Can.localStack {a : e.X → Word}
    (h : Can e (fun x => put [] (s x)) (fun x => put (a x) (t x))) :
    Can e s t := by
  let ι : Option I ↪ I ⊕ Unit :=
    ⟨fun j => j.elim (.inr ()) Sum.inl,by rintro (_|_) (_|_) <;> simp⟩
  refine Can.hideDirty Unit (r:=fun x _ => a x) (h.rename ι ?_ ?_ ?_)
  · rintro x (_|_) <;> rfl
  · rintro x (_|_) <;> rfl
  · rintro x (i|⟨⟩) hi
    · exact (hi (some i) rfl).elim
    · exact (hi none rfl).elim

theorem Can.bind (h : Realizes e s f)
    (k : Can e (fun x => put (f x) (s x)) (fun x => put (g x) (t x))) :
    Can e s t := Can.localStack (Can.seq h k)

theorem Can.pad {a : e.X → Word} (h : Can e s t) :
    Can e (fun x => put (a x) (s x)) (fun x => put (a x) (t x)) := by
  refine h.rename ⟨some,fun _ _ => Option.some.inj⟩ (fun _ _ => rfl) (fun _ _ => rfl) ?_
  rintro x (_|i) hi
  · rfl
  · exact (hi i rfl).elim

theorem Can.swap {a b c d : e.X → Word}
    (h : Can e (fun x => put (a x) (put (b x) (s x)))
      (fun x => put (c x) (put (d x) (t x)))) :
    Can e (fun x => put (b x) (put (a x) (s x)))
      (fun x => put (d x) (put (c x) (t x))) := by
  let ι : Option (Option I) ↪ Option (Option I) :=
    ⟨(fun | none => some none | some none => none | some (some i) => some (some i)),
      by rintro (_|(_|i)) (_|(_|j)) <;> simp⟩
  refine h.rename ι ?_ ?_ ?_
  · rintro x (_|(_|i)) <;> rfl
  · rintro x (_|(_|i)) <;> rfl
  · rintro x (_|(_|i)) hi
    · exact (hi (some none) rfl).elim
    · exact (hi none rfl).elim
    · exact (hi (some (some i)) rfl).elim

theorem Can.erase (a : e.X → Word) (ha : Small e (fun x => (a x).length))
    (s : e.X → I → Word) :
    Can e (fun x => put (a x) (s x)) (fun x => put [] (s x)) := by
  refine fan none (fun _ => False) id ha (fun _ => rfl) (by simp) ?_
  rintro x (_|i) hi _
  · contradiction
  · rfl

namespace Realizes

theorem arg (i : I) (h : Small e (fun x => (s x i).length)) :
    Realizes e s (fun x => s x i) := by
  refine Can.copy (some i) none (by simp) h (fun _ => rfl) (fun _ => rfl) ?_
  rintro x (_|j) hj
  · contradiction
  · rfl

theorem pull (h : Realizes e s f) (p : d.X → e.X) (hw : ∀ y, e.word (p y) = d.word y) :
    Realizes d (fun y => s (p y)) (fun y => f (p y)) := Can.pull h p hw

theorem const (a : Word) : Realizes e s (fun _ => a) := by
  induction a with
  | nil => exact Can.same _
  | cons b v ih =>
    refine Can.seq ih (Can.single (fun h i => i.elim (push b (h none)) (fun j => stay (h (some j)))) ?_)
    rintro x (_|i)
    · exact push_eq _ _
    · exact stay_eq _

theorem pad (h : Realizes e s f) (a : e.X → Word) :
    Realizes e (fun x => put (a x) (s x)) f :=
  Can.swap (Can.pad (a:=a) h)

theorem withValue {a : e.X → Word} (h : Realizes e s f)
    (k : Can e (fun x => put (f x) (put [] (s x)))
      (fun x => put (a x) (put (g x) (s x)))) : Realizes e s g :=
  Can.bind (h.pad (fun _ => [])) k

theorem bind (h : Realizes e s f)
    (k : Realizes e (fun x => put (f x) (s x)) g) : Realizes e s g :=
  h.withValue (a:=f) (Can.swap k)

theorem rev (h : Realizes e s f) : Realizes e s (fun x => (f x).reverse) := by
  refine h.withValue (a:=fun _ => []) (Can.transfer none (some none) (by simp)
    h.small (fun _ => rfl) (by intro; simp) ?_)
  rintro x (_|(_|i)) hi hj <;> first | contradiction | rfl

theorem append (h : Realizes e s f) (k : Realizes e s g) :
    Realizes e s (fun x => f x ++ g x) := by
  refine h.rev.withValue (a:=fun _ => []) (Can.seq (Can.pad (a:=fun x => (f x).reverse) k) ?_)
  refine Can.transfer none (some none) (by simp) h.rev.small (fun _ => rfl) ?_ ?_
  · intro x; simp
  · rintro x (_|(_|i)) hi hj <;> first | contradiction | rfl

theorem branch {p : e.X → Prop} [∀ x, Decidable (p x)]
    (h : Realizes e s (fun x => [decide (p x)]))
    (k : Realizes (e.restrict p) (fun x => s x.1) (fun x => f x.1))
    (l : Realizes (e.restrict (fun x => ¬p x)) (fun x => s x.1) (fun x => f x.1)) :
    Realizes e s f :=
  h.withValue (a:=fun x => [decide (p x)])
    (Can.branch (p:=p) (fun a => (a none).getD false) (fun _ => rfl)
      (Can.pad k) (Can.pad l))

end Realizes
end Bridge

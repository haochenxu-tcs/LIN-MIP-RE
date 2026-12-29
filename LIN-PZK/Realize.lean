import ScanCode

/-! Compilation of the word language into polynomially clocked binary stacks.
A loop owns three registers: the remaining count, the current index and
the current value. Its body may use all original arguments. -/
noncomputable section
namespace Bridge
open Fast
attribute [local instance] finiteOption
set_option maxHeartbeats 1000000
set_option Elab.async false

variable {I : Type} {e d : Env} {s : e.X → I → Word}

private def registers (s : e.X → I → Word) (n : e.X → ℕ) (v : e.X → ℕ → Word)
    (x : e.X) (j : ℕ) : Option (Option (Option I)) → Word :=
  put (unary (n x - j)) (put (unary j) (put (v x j) (s x)))

private theorem smallEntry {n : e.X → ℕ} {v : e.X → ℕ → Word} (h : Space e n v) :
    Small (e.idx n) (fun y => (v y.1 y.2.val).length) := by
  obtain ⟨a,b,h⟩ := h
  exact ⟨a,b,fun y => h _ _ y.2.isLt.le⟩

private theorem loopBody {n : e.X → ℕ} {v : e.X → ℕ → Word}
    (hb : Space e n v)
    (h : Realizes (e.idx n) (fun y => registers s n v y.1 y.2.val)
      (fun y => v y.1 (y.2.val+1))) :
    Can (e.idx n) (fun y => registers s n v y.1 y.2.val)
      (fun y => registers s n v y.1 (y.2.val+1)) := by
  let d := e.idx n
  let j := fun y : d.X => y.2.val
  let left := fun y : d.X => unary (n y.1 - j y)
  let index := fun y : d.X => unary (j y)
  let old := fun y : d.X => v y.1 (j y)
  let new := fun y : d.X => v y.1 (j y+1)
  let args := fun y : d.X => s y.1
  have rem := Can.erase old (smallEntry hb) args
  have erase := (((rem.pad (a:=index)).pad (a:=left)).pad (a:=fun y => (new y).reverse))
  let updated := fun y : d.X => put (left y) (put (index y) (put (new y) (args y)))
  refine Can.seq (t:=updated) ?_ ?_
  · refine Can.localStack (a:=fun _ => []) (Can.seq h.rev (Can.seq erase ?_))
    refine Can.transfer none (some (some (some none))) (by simp) h.rev.small
      (fun _ => rfl) ?_ ?_
    · intro y
      simp [updated,new,j]
    · rintro y (_|(_|(_|(_|i)))) hi hj <;> first | contradiction | rfl
  · refine Can.single (fun a i => match i with
      | none => pop
      | some none => push true (a i)
      | some (some _) => stay (a i)) ?_
    rintro y (_|(_|i))
    · have hl := y.2.isLt
      have he : n y.1 - j y = (n y.1 - (y.2.val+1))+1 := by unfold j; omega
      simp only [updated,registers,put_none,left,he,unary,List.replicate_succ,pop_eq,List.tail_cons]
      rfl
    · change (push true (index y).head?).val ++ (index y).tail = unary (y.2.val+1)
      rw [push_eq]
      exact List.replicate_succ.symm
    · exact stay_eq _

private theorem runLoop {n : e.X → ℕ} {v : e.X → ℕ → Word}
    (hn : Realizes e s (fun x => unary (n x))) (hz : Realizes e s (fun x => v x 0))
    (hb : Space e n v)
    (h : Realizes (e.idx n) (fun y => registers s n v y.1 y.2.val)
      (fun y => v y.1 (y.2.val+1))) : Realizes e s (fun x => v x (n x)) := by
  have hn' : Small e n := by simpa only [unary_length] using hn.small
  let p : (Option (Option (Option I)) → Option Bool) → Bool := fun a => (a none).isSome
  have test (x : e.X) (i : ℕ) (_ : i ≤ n x) :
      p (heads (registers s n v x i)) = decide (i < n x) := by
    simp only [p,heads,registers,put_none,unary]
    cases he : n x - i with
    | zero => simp [show ¬ i < n x by omega]
    | succ m => simp [List.replicate_succ,show i < n x by omega]
  have loop := Can.iterate hn' (registers s n v) p test (loopBody hb h)
  have init := (hn.pad (fun x => v x 0)).pad (fun _ => [])
  have endLoop := Can.localStack (a:=fun x => unary (n x - n x)) (Can.seq init loop)
  exact Can.seq hz (Can.localStack (a:=fun x => unary (n x)) endLoop)

/-- Compilation is stable under substitution of argument routines.
The state space may change, while the charged input word is unchanged. -/
private def Compiles (e : Env) (f : e.X → Word) : Prop :=
  ∀ {d : Env} {I : Type} [Finite I] (s : d.X → I → Word) (p : d.X → e.X),
    (∀ y, e.word (p y) = d.word y) →
    Realizes d s d.word →
    (∀ g : e.X → Word, e.input g → Realizes d s (fun y => g (p y))) →
    Realizes d s (fun y => f (p y))

private theorem usePrior {n : e.X → ℕ} {v : e.X → ℕ → Word} {f : e.X → Word}
    (h : Realizes e s f) : Realizes (e.idx n)
      (fun y => registers s n v y.1 y.2.val) (fun y => f y.1) :=
  (((h.pull (d:=e.idx n) (fun y => y.1) (fun _ => rfl)).pad
    (fun y => v y.1 y.2.val)).pad (fun y => unary y.2.val)).pad
      (fun y => unary (n y.1 - y.2.val))

private theorem compile {f : e.X → Word} (h : W e f) : Compiles e f := by
  induction h with
  | arg h _ =>
    intro d I _ s p hw hs hi
    exact hi _ h
  | const a =>
    intro d I _ s p hw hs hi
    exact .const a
  | read =>
    intro d I _ s p hw hs hi
    rw [funext hw]
    exact hs
  | pull _ r hr ha ih =>
    intro d I _ s p hw hs hi
    exact ih s (fun y => r (p y)) (fun y => (hr _).trans (hw y)) hs
      (fun g hg => hi _ (ha _ hg))
  | rev _ ih =>
    intro d I _ s p hw hs hi
    exact (ih s p hw hs hi).rev
  | append _ _ i j =>
    intro d I _ s p hw hs hi
    exact (i s p hw hs hi).append (j s p hw hs hi)
  | scan _ _ q step i j =>
    intro d I _ s p hw hs hi
    exact Realizes.scan q step (i s p hw hs hi) (j s p hw hs hi)
  | @split e b _ f _ _ _ i j k =>
    intro d I _ s p hw hs hi
    let c := fun y => b (p y)
    let l := fun y : (d.restrict c).X => y.1
    let r := fun y : (d.restrict (fun y => ¬ c y)).X => y.1
    refine Realizes.branch (p:=c) (i s p hw hs hi) ?_ ?_
    · refine j (d:=d.restrict c) (fun y => s (l y)) (fun y => ⟨p (l y),y.2⟩)
        (fun y => hw _) (hs.pull l (fun _ => rfl)) ?_
      rintro g ⟨f,hf,rfl⟩
      exact (hi _ hf).pull l (fun _ => rfl)
    · refine k (d:=d.restrict (fun y => ¬ c y)) (fun y => s (r y)) (fun y => ⟨p (r y),y.2⟩)
        (fun y => hw _) (hs.pull r (fun _ => rfl)) ?_
      rintro g ⟨f,hf,rfl⟩
      exact (hi _ hf).pull r (fun _ => rfl)
  | @loop e n v _ _ hb _ i j k =>
    intro d I _ s p hw hs hi
    let N := fun y => n (p y)
    let V := fun y => v (p y)
    have hN : Realizes d s (fun y => unary (N y)) := i s p hw hs hi
    have hn : Small d N := by simpa only [unary_length] using hN.small
    have hv : Space d N V := by
      obtain ⟨a,b,h⟩ := hb
      exact ⟨a,b,fun y i hi => by rw [← hw]; exact h _ _ hi⟩
    refine runLoop (n:=N) (v:=V) hN (j s p hw hs hi) hv ?_
    let U := fun y : (d.idx N).X => registers s N V y.1 y.2.val
    refine k (d:=d.idx N) U (fun y => ⟨p y.1,y.2⟩) (fun y => hw _) (usePrior hs) ?_
    rintro g (⟨f,hf,rfl⟩|h|h)
    · exact usePrior (hi f hf)
    · have he : g = (fun y => unary y.2.val) := funext fun y => eq_of_heq (h y)
      rw [he]
      refine Realizes.arg (s:=U) (some none) ?_
      simpa only [U,registers,put_some,put_none,unary_length] using hn.index
    · have he : g = (fun y => v y.1 y.2.val) := funext fun y => eq_of_heq (h y)
      rw [he]
      exact Realizes.arg (s:=U) (some (some none)) (smallEntry hv)

/-- The same fixed finite-control stack code and polynomial clock work
on every member of the family, given realizations of its declared inputs. -/
theorem W.realize {e : Env} {I : Type} [Finite I] {f : e.X → Word}
    {s : e.X → I → Word} (h : W e f) (hw : Realizes e s e.word)
    (hi : ∀ g : e.X → Word, e.input g → Realizes e s g) : Realizes e s f :=
  compile h (d:=e) s id (fun _ => rfl) hw hi

end Bridge

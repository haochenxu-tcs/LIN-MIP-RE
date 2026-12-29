import Advance.ScannerStream

/-! Forward simulation of a finite-control input transducer, including
early stopping and the zero-fuel case. -/
noncomputable section
set_option synthInstance.maxSize 6000
set_option maxHeartbeats 500000
namespace LinearTest.Time.Clock
open Primrec

namespace InputStep
variable (T : Stream)

abbrev Config := Option T.Q × Word × Word × Word

/-- New state, consume flag, first and second output fragments. -/
def control (p : Option T.Q × Option Bool) : Option T.Q × Bool × Word × Word :=
  match p.1 with
  | none => (none,false,[],[])
  | some s =>
    match T.step s p.2 with
    | .read t => (some t,true,[],[])
    | .emit b t => (some t,false,[b],[false])
    | .stop => (none,false,[],[true])

def advance (a : Config T) : Config T :=
  let c := control T (a.1,a.2.1.head?)
  (c.1,bif c.2.1 then a.2.1.tail else a.2.1,
    a.2.2.1 ++ c.2.2.1,a.2.2.2 ++ c.2.2.2)

def finish (a : Config T) : Option (Word × Word) :=
  bif a.1.isSome then none else some a.2.2

theorem done (n : ℕ) (x y z : Word) :
    steps (advance T) n (none,x,y,z) = (none,x,y,z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [steps,ih]
    simp [advance,control]

theorem iterate_succ {A : Type} (f : A → A) (n : ℕ) (x : A) :
    steps f (n+1) x = steps f n (f x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg f ih

theorem simulate (n : ℕ) (s : T.Q) (x y z : Word) :
    finish T (steps (advance T) n (some s,x,y,z)) =
      (T.run n s x).map (fun a => (y ++ a.1,z ++ a.2)) := by
  induction n generalizing s x y z with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ,Stream.run]
    cases h : T.step s x.head? with
    | read t => simp [advance,control,h,ih]
    | emit b t => simp [advance,control,h,ih,Option.map_map,Function.comp_def]
    | stop => simp [advance,control,h,done,finish]

theorem simulate_eval (n : ℕ) (x : Word) :
    finish T (steps (advance T) n (some T.init,x,[],[])) = T.eval n x := by
  rw [simulate,Stream.eval]
  simp

variable [Primcodable T.Q]
theorem advance_pr : Primrec (advance T) := by
  letI : Finite T.Q := T.finite
  letI := Fintype.ofFinite T.Q
  have hc : Primrec fun a : Config T => control T (a.1,a.2.1.head?) :=
    (dom_fintype (control T)).comp (fst.pair (list_head?.comp (fst.comp snd)))
  exact (fst.comp hc).pair
    ((Primrec.cond (fst.comp (snd.comp hc)) (list_tail.comp (fst.comp snd)) (fst.comp snd)).pair
      ((list_append.comp (fst.comp (snd.comp snd)) (fst.comp (snd.comp (snd.comp hc)))).pair
        (list_append.comp (snd.comp (snd.comp snd)) (snd.comp (snd.comp (snd.comp hc))))))

theorem finish_pr : Primrec (finish T) :=
  Primrec.cond (option_isSome.comp fst) (const none) (option_some.comp (snd.comp snd))

theorem iterate_pr {A : Type} [Primcodable A] {f : A → A} (hf : Primrec f) :
    Primrec₂ (steps f) := by
  refine Primrec₂.mk ((nat_rec' (h:=fun _ p => f p.2) fst snd
    ((hf.comp (snd.comp snd)).to₂)).of_eq ?_)
  intro a
  generalize a.1 = n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg f ih

end InputStep

theorem streamEval_pr (T : Stream) : Primrec₂ T.eval := by
  letI : Finite T.Q := T.finite
  letI := symbolCode T.Q
  refine Primrec₂.mk (((InputStep.finish_pr T).comp
    ((InputStep.iterate_pr (InputStep.advance_pr T)).comp fst
      ((const (some T.init)).pair (snd.pair (const ([],[])))))).of_eq ?_)
  exact fun _ => InputStep.simulate_eval T _ _

end LinearTest.Time.Clock

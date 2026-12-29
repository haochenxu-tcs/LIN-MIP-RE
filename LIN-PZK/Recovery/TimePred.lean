import Recovery.TimeRound
import Recovery.TimeOps
import LinearTest.TableOffset

/-! # Computing the full bin predicate of the external test (P F.1)

The input has one lane each for the code E and the independent addresses
a and b. A fixed finite pattern of bin labels is supplied in a further lane.
All arithmetic involving the varying width has already been implemented by
scans. The residual lookup table has no argument depending on that width.
-/
namespace LinearTest.Time
open Table8 Run

abbrev Pattern := (Option (Fin 5) → Window) × Window × Window × Window

def mixTable (base g t : Window) (n : Fin 8) (s : Step) : ℤ :=
  let c := round (((windowLabel base).val : ℚ)/8 + (n.val : ℚ)/8 - ((windowLabel g).val : ℚ)/8)
  windowPhase g s - windowPhase base s + c * windowPhase t s

theorem mixTable_ok {m : ℕ} (x : Digits m) (base g t : Window) (s : Step) :
    mixTable base g t (top x) s = windowMix base g t (num x) s := by
  unfold mixTable windowMix
  rw [round_top]

def wrapTable (f : Bool) : ℤ := if f then 1 else 0

theorem wrapTable_ok {m : ℕ} (x y : Digits m) :
    wrapTable (overflow x y) = Run.wrap (num x) (num y) := by
  unfold wrapTable Run.wrap
  simp only [overflow_iff]

def predicate (w : Pattern) (n : Fin 5 → Fin 8) (f : Fin 3 → Bool) : Bool :=
  let g := w.1
  let t := w.2.1
  let d := w.2.2.1
  let y := w.2.2.2
  let T (j : Fin 5) (s : Step) := mixTable (g none) (g (some j)) t (n j) s
  let Z := windowPhase t .zero
  allB [windowProbe (g (some 0)),windowProbe (g none),windowProbe t,
    twist (T 2 .zero - T 0 .zero - T 1 .zero + wrapTable (f 0) * Z),
    twist (T 3 .zero - T 0 .zero + wrapTable (f 1) * Z - windowPhase d .zero),
    twist (T 4 .zero - T 0 .zero + wrapTable (f 2) * Z - windowPhase y .zero),
    angle 30 (T 0 .inner - T 0 .zero)]

namespace Program
variable {A B : Type} [Finite A] [Finite B] {m : ℕ}

omit [Finite A] in
private theorem num_eval (e : Program A Bool) (x : Bus A m) : num (e.eval m x) = e.run x := rfl

theorem site_ok (e a b : Program A Bool) (x : Bus A m) (j : Fin 5) :
    (site e a b j).run x = sites (e.run x) (a.run x,b.run x) (some j) := by
  fin_cases j <;> simp [site,sites,run_plus,run_unit]

def checks (w : Program A Pattern) (e a b : Program A Bool) : Program A Bool :=
  let q := five fun j => (site e a b j).coarse
  let f := triple fun j => a.wrapped (inc e b j)
  (w.both (q.both f)).seq (.table fun u => predicate u.1 u.2.1 u.2.2)

set_option maxHeartbeats 800000 in
theorem checks_ok (w : Program A Pattern) (e a b : Program A Bool) (x : Bus A m) (k : Fin m) :
    let u := w.eval m x k
    (checks w e a b).eval m x k =
      extCheck u.1 u.2.1 u.2.2.1 u.2.2.2 (e.run x) (a.run x,b.run x) := by
  dsimp only
  change predicate (w.eval m x k)
    ((five fun j => (site e a b j).coarse).eval m x k)
    ((triple fun j => a.wrapped (inc e b j)).eval m x k) = _
  simp only [predicate,extCheck,eval_five,eval_triple,eval_coarse,eval_wrapped,
    mixTable_ok,wrapTable_ok,num_eval,site_ok]
  simp [inc,run_unit]

end Program
end LinearTest.Time


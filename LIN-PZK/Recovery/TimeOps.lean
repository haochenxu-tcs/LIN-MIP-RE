import Recovery.TimeMatrix

namespace LinearTest.Time.Program
variable {A B : Type} [Finite A] [Finite B] {m : ℕ}

def five (p : Fin 5 → Program A B) : Program A (Fin 5 → B) :=
  ((p 0).both ((p 1).both ((p 2).both ((p 3).both (p 4))))).seq (.table fun b j =>
    match j.val with
    | 0 => b.1
    | 1 => b.2.1
    | 2 => b.2.2.1
    | 3 => b.2.2.2.1
    | _ => b.2.2.2.2)

omit [Finite A] in
theorem eval_five (p : Fin 5 → Program A B) (x : Bus A m) (i : Fin 5) (k : Fin m) :
    (five p).eval m x k i = (p i).eval m x k := by
  fin_cases i <;> rfl

def site (e a b : Program A Bool) (j : Fin 5) : Program A Bool :=
  match j.val with
  | 0 => a
  | 1 => b
  | 2 => a.plus b
  | 3 => a.plus unitWord
  | _ => a.plus e

def inc (e b : Program A Bool) (j : Fin 3) : Program A Bool :=
  match j.val with
  | 0 => b
  | 1 => unitWord
  | _ => e

end LinearTest.Time.Program

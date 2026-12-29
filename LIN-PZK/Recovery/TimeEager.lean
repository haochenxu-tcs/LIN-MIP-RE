import Recovery.TimeBus

/-! # Buffered implementation of scan programs

Program.eval is a functional specification. In particular, calling it as
a Lean function at every index could repeat a subcomputation. This interpreter
materializes outputs, so a consumer can reuse them. The second component
counts finite-alphabet sweep steps in the scan model. It is independent of
the representation costs of Lean objects in the runtime system.
-/
namespace LinearTest.Time.Program
variable {A B : Type} {m : ℕ}

/-- The vector is built before its accessor is returned. -/
def contents (v : Vector A m) : Bus A m := fun i => v[i.val]

theorem buffer_eq (x : Bus A m) : contents (Vector.ofFn x) = x := by
  funext i
  exact Vector.getElem_ofFn i.isLt

/-- A scan counts a forward and backward crossing per column, plus turning
at the two end markers. -/
def sweep : ℕ → ℕ
  | 0 => 2
  | n+1 => sweep n + 2

theorem sweep_eq (n : ℕ) : sweep n = pass n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sweep,ih];unfold pass;omega

def execute {A B : Type} : Program A B → ∀ m, Bus A m → Vector B m × ℕ
  | @Program.table _ _ _ _ f,m,x => (Vector.ofFn (fun i => f (x i)),sweep m)
  | @Program.scanL _ _ _ _ _ _ s f,m,x => (Vector.ofFn (scan f m s x),sweep m)
  | @Program.report _ _ _ _ s f,m,x =>
    let t := fold f m s x
    (Vector.ofFn (fun _ => t),2*sweep m)
  | @Program.next _ _ b,m,x => (Vector.ofFn (shift b x),2*sweep m)
  | .seq p q,m,x =>
    let y := p.execute m x
    let z := q.execute m (contents y.1)
    (z.1,y.2 + z.2)
  | .both p q,m,x =>
    let y := p.execute m x
    let z := q.execute m x
    (Vector.ofFn (fun i => (contents y.1 i,contents z.1 i)),y.2 + z.2 + 2*sweep m)
  | .loop p,m,x =>
    steps (fun s =>
      let y := p.execute m (contents s.1)
      (y.1,s.2 + (y.2 + sweep m))) m (Vector.ofFn x,sweep m)

private theorem repeat_cost (f : Bus A m → Bus A m) (x : Bus A m) (k cost init : ℕ) :
    steps (fun s : Vector A m × ℕ => (Vector.ofFn (f (contents s.1)),s.2 + cost)) k
      (Vector.ofFn x,init) = (Vector.ofFn (steps f k x),init + k * cost) := by
  induction k with
  | zero => simp only [steps,Nat.zero_mul,Nat.add_zero]
  | succ k ih => simp only [steps,ih,buffer_eq,Nat.succ_mul,Nat.add_assoc]

theorem execute_spec (p : Program A B) (m : ℕ) (x : Bus A m) :
    p.execute m x = (Vector.ofFn (p.eval m x),p.time m) := by
  induction p with
  | seq p q ih jh => simp only [execute,eval,time,ih,jh,buffer_eq]
  | both p q ih jh => simp only [execute,eval,time,ih,jh,sweep_eq,buffer_eq]
  | loop p ih => simp only [execute,eval,time,ih,sweep_eq,repeat_cost]
  | _ => simp only [execute,eval,time,sweep_eq]

theorem execute_polynomial (p : Program A B) (m : ℕ) (x : Bus A m) :
    contents (p.execute m x).1 = p.eval m x ∧
    (p.execute m x).2 ≤ p.coeff * (m+1)^p.degree := by
  rw [execute_spec]
  exact ⟨buffer_eq _,p.polynomial m⟩

end LinearTest.Time.Program

import PZK
import LastSyntax

namespace PZK.LastMile

open LinearTest Game Parity TapeRecord
variable {R V : Type} [DecidableEq R] [DecidableEq V] {t : ℕ}
    (s : Bits t → TapeRecord R V)

def source (s : Bits t → TapeRecord R V) : Oracle where
  N := 2^t
  single j := (s (coins t j)).single
  rhs j := (s (coins t j)).rhs
  sameRow i j := decide (rowAt s i = rowAt s j)
  samePort i j := decide (portAt s i = portAt s j)

set_option maxHeartbeats 600000
attribute [local irreducible] plans

namespace Term

variable (o : Oracle) (u v : ℕ)

@[simp] theorem eval_a : a.eval o u v = u := rfl
@[simp] theorem eval_b : b.eval o u v = v := rfl
@[simp] theorem eval_lit (k : ℕ) : (lit k).eval o u v = k := rfl

theorem eval_bin (op : Op) (x y : Term) :
    (bin op x y).eval o u v = op.eval o (x.eval o u v) (y.eval o u v) := rfl

theorem eval_branch (k : ℕ) (x : Term) (f : Fin (k+1) → Term) :
    (branch k x f).eval o u v =
      (f ⟨x.eval o u v % (k+1), Nat.mod_lt _ (by omega)⟩).eval o u v := rfl

theorem eval_index {k : ℕ} {x : Term} (f : Fin (k+1) → Term)
    (i : Fin (k+1)) (h : x.eval o u v = i.val) :
    (branch k x f).eval o u v = (f i).eval o u v := by
  rw [eval_branch]
  exact congrArg (fun j => (f j).eval o u v)
    (Fin.ext (by simp only [h,Nat.mod_eq_of_lt i.isLt]))

def cond (x yes no : Term) := branch 1 x fun i => if i.val = 1 then yes else no

theorem eval_cond {x : Term} (yes no : Term) {p : Bool} (h : x.eval o u v = p.toNat) :
    (cond x yes no).eval o u v = if p then yes.eval o u v else no.eval o u v := by
  rw [cond,eval_branch]
  cases p <;> simp [h]

theorem eval_last (k : ℕ) (test arg : Term) :
    (last k test arg).eval o u v =
    (LastMile.scan (fun i => test.run o i (arg.eval o u v)) (k*o.N)).1 := rfl

/-- A scan uses only an equality test on two source identifiers. -/
theorem measured_last {X : Type} [DecidableEq X] (f : ℕ → X)
    (test : Term) (h : ∀ i j, test.eval o i j = (decide (f i = f j)).toNat)
    (k : ℕ) (x : Term) :
    (last k test x).eval o u v = (measured f (f (x.eval o u v)) (k*o.N)).1 := by
  rw [eval_last]
  generalize k*o.N = n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [LastMile.scan,measured]
    have hh : (test.run o n (x.eval o u v)).1 = _ := h n (x.eval o u v)
    simp only [hh, ih, Bool.toNat_eq_one, decide_eq_true_eq]
    split <;> rfl

/-- A second use of the same loop implements the numerical public scans. -/
theorem numeric_last (r : Binary.Reader) (test : Term)
    (h : ∀ i j, test.eval o i j = (decide ((r i).1 = (r j).1)).toNat)
    (k : ℕ) (x : Term) :
    (last k test x).eval o u v = (Binary.scan r (x.eval o u v) (k*o.N)).1 := by
  rw [eval_last]
  generalize k*o.N = n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [LastMile.scan,Binary.scan_succ]
    have hh : (test.run o n (x.eval o u v)).1 = _ := h n (x.eval o u v)
    simp only [hh, ih, Bool.toNat_eq_one, decide_eq_true_eq]

/-- The first representative scan uses a source row tape, before slot selection. -/
def row (j : Term) := last 1 (bin .sameRow a b) (bin .div j (lit 256))

theorem eval_row (j : Term) :
    (row j).eval (source s) u v = (rowScan s (j.eval (source s) u v)).1 := by
  rw [row,measured_last _ _ _ (rowAt s) _ (fun _ _ => rfl), one_mul]
  rfl

def rawPort (j : Term) (i : Fin 4) :=
  last 4 (bin .samePort a b) (bin .add (bin .mul (lit 4) (row j)) (lit i.val))

omit [DecidableEq R] [DecidableEq V] in
private theorem portAt_eq (x : ℕ) (i : Fin 4) :
    portAt s (4*x+i.val) = (s (coins t x)).label i := by
  rw [portAt,show (4*x+i.val)/4 = x by omega,
    show col (4*x+i.val) = i from Fin.ext (show (4*x+i.val)%4 = i.val by omega)]

theorem eval_rawPort (j : Term) (i : Fin 4) :
    (rawPort j i).eval (source s) u v = (portScan s (j.eval (source s) u v) i).1 := by
  rw [rawPort,measured_last _ _ _ (portAt s) _ (fun _ _ => rfl)]
  simp only [eval_bin,eval_lit,Op.eval,eval_row,portAt_eq]
  rfl

def width (j : Term) := cond (single (row j)) (lit 1) (lit 4)

theorem eval_width (j : Term) :
    (width j).eval (source s) u v = (s (selected s (j.eval (source s) u v))).arity := by
  have h : (single (row j)).eval (source s) u v =
      (s (selected s (j.eval (source s) u v))).single.toNat := by
    change (s (coins t ((row j).eval _ _ _))).single.toNat = _
    rw [eval_row]
    rfl
  rw [width,eval_cond _ _ _ _ _ h]
  rfl

def column (j : Term) (i : Fin 4) :=
  cond (bin .lt (lit i.val) (width j)) (rawPort j i) (lit 0)

theorem eval_column (j : Term) (i : Fin 4) :
    (column j i).eval (source s) u v = operand s (j.eval (source s) u v) i := by
  have h : (bin .lt (lit i.val) (width j)).eval (source s) u v =
      (decide (i.val < (s (selected s (j.eval (source s) u v))).arity)).toNat := by
    rw [eval_bin,eval_width]
    rfl
  rw [column,eval_cond _ _ _ _ _ h,eval_rawPort]
  simp only [decide_eq_true_eq,operand,eval_lit]

def compute (j : Term) : Expr → Term
  | .lit k => lit k
  | .row => row j
  | .col i => column j i
  | .pair x y => bin .pair (compute j x) (compute j y)
  | .low x y => bin .low (compute j x) (compute j y)
  | .high x y => bin .high (compute j x) (compute j y)

theorem eval_compute (j : Term) (e : Expr) :
    (compute j e).eval (source s) u v =
      e.eval (rowScan s (j.eval (source s) u v)).1 (operand s (j.eval (source s) u v)) := by
  induction e <;> simp only [compute,Expr.eval,eval_lit,eval_row,eval_column,eval_bin,Op.eval, *]

/-- The entire table is compiled to a finite tree of branches. -/
def lookup (j : Term) (f : Plan → Term) : Term :=
  branch 4 (width j) fun w =>
    cond (rhs (row j))
      (branch 255 j fun d => f (plans w true d))
      (branch 255 j fun d => f (plans w false d))

theorem eval_lookup (j : Term) (f : Plan → Term) :
    (lookup j f).eval (source s) u v =
    (f (Binary.tableAt plans (control s (j.eval (source s) u v)))).eval (source s) u v := by
  let key := control s (j.eval (source s) u v)
  have h : (rhs (row j)).eval (source s) u v = key.2.1.toNat := by
    change (s (coins t ((row j).eval _ _ _))).rhs.toNat = _
    rw [eval_row]
    rfl
  rw [lookup,eval_index _ _ _ _ key.1 (eval_width s u v j),eval_cond _ _ _ _ _ h]
  change _ = (f (plans key.1 key.2.1 key.2.2)).eval _ _ _
  cases he : key.2.1 <;> rfl

def name (j : Term) := lookup j (fun p => compute j p.name)
def label (j : Term) (i : Fin 4) := lookup j (fun p => compute j (p.label i))
def isSingle (j : Term) := lookup j (fun p => lit p.single.toNat)
def parityBit (j : Term) := lookup j (fun p => lit p.rhs.toNat)

theorem eval_name (j : Term) :
    (name j).eval (source s) u v = (execute s (j.eval (source s) u v)).name := by
  rw [name,eval_lookup,eval_compute,execute_run]
  rfl

theorem eval_label (j : Term) (i : Fin 4) :
    (label j i).eval (source s) u v = (execute s (j.eval (source s) u v)).label i := by
  rw [label,eval_lookup,eval_compute,execute_run]
  rfl

theorem eval_isSingle (j : Term) :
    (isSingle j).eval (source s) u v = (execute s (j.eval (source s) u v)).single.toNat := by
  rw [isSingle,eval_lookup,execute_run]
  rfl

theorem eval_parityBit (j : Term) :
    (parityBit j).eval (source s) u v = (execute s (j.eval (source s) u v)).rhs.toNat := by
  rw [parityBit,eval_lookup,execute_run]
  rfl

def cell (j : Term) := branch 3 j (fun i => label (bin .div j (lit 4)) i)

theorem eval_cell (j : Term) :
    (cell j).eval (source s) u v = (labels s 0 (j.eval (source s) u v)).1 := by
  rw [cell,eval_branch,eval_label]
  rfl

def publicRow (j : Term) := last 256 (bin .eq (name a) (name b)) j
def publicPort (j i : Term) :=
  last 1024 (bin .eq (cell a) (cell b)) (bin .add (bin .mul (lit 4) j) i)

theorem eval_publicRow (j : Term) :
    (publicRow j).eval (source s) u v = draw s (j.eval (source s) u v) := by
  rw [publicRow,numeric_last _ _ _ (names s 0) _ (by
    intro a b
    rw [eval_bin,eval_name,eval_name]
    rfl),draw]
  have h : 256*(source s).N = 2^(t+8) := by
    change 256*2^t = _
    rw [mul_comm,pow_add]; rfl
  rw [h]

theorem eval_publicPort (j i : Term) :
    (publicPort j i).eval (source s) u v =
      port s (j.eval (source s) u v) (i.eval (source s) u v) := by
  rw [publicPort,numeric_last _ _ _ (labels s 0) _ (by
    intro a b
    rw [eval_bin,eval_cell,eval_cell]
    rfl),port]
  have h : 1024*(source s).N = 4*2^(t+8) := by
    change 1024*2^t = _
    rw [pow_add,show (2:ℕ)^8 = 256 from rfl]
    omega
  rw [h]
  rfl

end Term


/- The fixed list of outputs of the verification and simulation routines.
   The verifier uses the first four outputs. The simulator uses only
   the arity and parity of the public row and four comparisons. -/
open Term

def rowCode := publicRow a
def ixCode := cond (isSingle rowCode) (lit 0) b
def colCode := publicPort rowCode ixCode
def arCode := isSingle a
def rhsCode := parityBit a
def hitCode (i : Fin 4) := bin .eq (publicPort a (lit i.val)) b

/-- A compact incidence state, stored only by the verifier. -/
def sample (o : Oracle) (j : ℕ) (i : Fin 4) :=
  ((rowCode.eval o j i.val,colCode.eval o j i.val),ixCode.eval o j i.val)

theorem sample_correct (j : ℕ) (i : Fin 4) :
    sample (source s) j i =
      (ask s j i,if (execute s (draw s j)).single then 0 else i.val) := by
  have hi : ixCode.eval (source s) j i.val =
      if (execute s (draw s j)).single then 0 else i.val := by
    rw [ixCode,eval_cond _ _ _ _ _ (eval_isSingle s j i.val rowCode),rowCode,
      eval_publicRow,eval_a,eval_b,eval_lit]
  rw [sample,colCode,eval_publicPort,hi,rowCode,eval_publicRow,eval_a]
  rfl

/-- Only legal replies, represented by at most four bits, are accepted.
    The table input includes no unbounded name or integer. -/
def gradeTable (rhs : Bool) (i : Fin 4) {k : Fin 5} (answer : Fin k.val → Bool)
    (bob : Bool) : Bool :=
  let w := List.ofFn answer
  (decide ((w.map Bool.toNat).sum % 2 = 1) == rhs) && ((w[i.val]?.getD false) == bob)

def check (o : Oracle) (r : ℕ) (i : Fin 4) {k : Fin 5} (answer : Fin k.val → Bool)
    (bob : Bool) : Bool :=
  gradeTable (decide (rhsCode.eval o r 0 = 1)) i (k:=k) answer bob

private theorem toBit (p : Bool) : decide (p.toNat = 1) = p := by cases p <;> rfl

theorem check_correct (r : ℕ) (i : Fin 4) {k : Fin 5} (answer : Fin k.val → Bool)
    (bob : Bool) :
    check (source s) r i (k:=k) answer bob = grade s r i.val (List.ofFn answer) bob := by
  simp only [check,rhsCode,eval_parityBit,eval_a,toBit]
  rfl

/-- The postprocessor takes six bits and a triple of fair coins. -/
def outputTable (one rhs : Bool) (hits : Fin 4 → Bool)
    (c : Simulation.Coins) : List Bool × Bool :=
  let n := if one then 1 else 4
  let hit (i : Fin n) := hits (col i.val)
  let ans : Fin n → Bool := Simulation.alice rhs c
  (List.ofFn ans, if ∃ i, hit i = true then decide (∃ i, hit i = true ∧ ans i = true)
    else c.2.2)

def simulator (o : Oracle) (r u : ℕ) (c : Simulation.Coins) : List Bool × Bool :=
  outputTable (decide (arCode.eval o r u = 1)) (decide (rhsCode.eval o r u = 1))
    (fun i => decide ((hitCode i).eval o r u = 1)) c

theorem simulator_correct (r u : ℕ) (c : Simulation.Coins) :
    simulator (source s) r u c = simulate s r u c := by
  let n := if (execute s r).single then 1 else 4
  have hit (i : Fin n) : decide ((hitCode (col i.val)).eval (source s) r u = 1) =
      decide (port s r i.val = u) := by
    have hi : i.val < 4 := i.isLt.trans_le (by unfold n; split <;> decide)
    simp only [hitCode,eval_bin,eval_publicPort,eval_a,eval_b,eval_lit,Op.eval,
      Bool.toNat_eq_one,decide_eq_true_eq,col,Nat.mod_eq_of_lt hi]
  rw [simulator,arCode,rhsCode,eval_isSingle,eval_parityBit,eval_a,toBit,toBit]
  simp only [outputTable,simulate,Runtime.emit,hit]

/-- A single, fixed vector of programs, before the source sampler, tape
    width, input and numerical parameters are chosen. -/
def programs : Fin 9 → Term := fun i =>
  match i.val with
  | 0 => rowCode
  | 1 => colCode
  | 2 => ixCode
  | 3 => arCode
  | 4 => rhsCode
  | n+5 => hitCode (col n)

theorem hit_program (i : Fin 4) :
    programs ⟨i.val+5,by omega⟩ = hitCode i := by
  change hitCode (col i.val) = _
  rw [col_val]

theorem program_bounds (z : ℕ → ℕ) (hz : Small z) :
    ∃ p, Small p ∧ ∀ n (o : Oracle) u v,
      o.N ≤ z n → u ≤ z n → v ≤ z n → ∀ i,
      ((programs i).run o u v).2 ≤ p n := by
  choose f h h' using fun i => (programs i).bound z hz
  obtain ⟨p,hp,hq⟩ := Small.finite f h
  exact ⟨p,hp,fun n o u v h₁ h₂ h₃ i => (h' i n o u v h₁ h₂ h₃).trans (hq i n)⟩

end PZK.LastMile


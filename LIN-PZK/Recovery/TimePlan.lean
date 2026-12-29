import Recovery.TimePred
import Recovery.TimeDraw
import LinearTest.TableLaw

/-! # A fixed scan program for the arithmetic bit-table plan

The polynomial H is fixed before the width is specified. The sample
window has arity H bits, with no dependence on the address width.
The finite lookup on that window uses the actual uniform decoder and
the two arithmetic tests. All variable-width steps of the external test
are performed by the programs in TimePred.
-/
noncomputable section
namespace LinearTest.Time
open Table8 Arithmetic Parity
open scoped Classical
variable {m k : ℕ} (H : PolyGate.Poly k)

abbrev Inputs := Bits (arity H) × Bool × Bool × Bool

def taps (w : Bits (arity H)) : Pattern :=
  let W : Samples H := readWindow (J := Token H) (U := Move) w
  (front H W (.inr false),front H W (.inr true) none,
    wire H W .scale,wire H W (.old (PolyGate.code H)))

def localTable (w : Bits (arity H)) (ext : Bool) : Bool :=
  let W : Samples H := readWindow (J := Token H) (U := Move) w
  Run.allB [testAt .unit (Circuit H) (wire H W) (cover H W),
    decide (∀ i, innerCheck (wire H W (.old i)) (wire H W .scale) (back H W i) = true),ext]

def codeLane : Program (Inputs H) Bool := .table (·.2.1)
def firstLane : Program (Inputs H) Bool := .table (·.2.2.1)
def secondLane : Program (Inputs H) Bool := .table (·.2.2.2)
def tapLane : Program (Inputs H) Pattern := .table fun z => taps H z.1

def externalTest : Program (Inputs H) Bool :=
  Program.checks (tapLane H) (codeLane H) (firstLane H) (secondLane H)

def checker : Program (Inputs H) Bool :=
  ((Program.table Prod.fst).both (externalTest H)).seq (.table fun s => localTable H s.1 s.2)

def load (e : Digits m) (v : Draw.Parameters m 0) (w : Bits (arity H)) : Bus (Inputs H) m :=
  fun i => (w,e i,v.1 i,v.2.1 i)

theorem checker_ok (hm : 0 < m) (e : Digits m) (v : Draw.Parameters m 0) (w : Bits (arity H))
    (i : Fin m) :
    (checker H).eval m (load H e v w) i = (plan H hm (num e)).accept v w := by
  change localTable H w ((externalTest H).eval m (load H e v w) i) = _
  rw [externalTest,Program.checks_ok]
  change localTable H w (extCheck (taps H w).1 (taps H w).2.1 (taps H w).2.2.1
    (taps H w).2.2.2 (num e) (num v.1,num v.2.1)) = _
  rw [num_address v.1,num_address v.2.1]
  rfl

/-- All variable-width queries of the plan. The wire key, step, and
choice among these six sites are independent of m. -/
def addressLane (s : Spot) : Program (Inputs H) Bool :=
  s.elim Program.zeros (Program.site (codeLane H) (firstLane H) (secondLane H))

theorem addressLane_ok (e : Digits m) (v : Draw.Parameters m 0) (w : Bits (arity H)) (s : Spot) :
    (addressLane H s).run (load H e v w) = sites (num e) (addressPair v) s := by
  cases s with
  | none => exact Program.run_zeros _
  | some j =>
    change (Program.site (codeLane H) (firstLane H) (secondLane H) j).run (load H e v w) = _
    rw [Program.site_ok]
    change sites (num e) (num v.1,num v.2.1) _ = _
    rw [num_address v.1,num_address v.2.1]
    rfl

def query (j : Fin (arity H)) : Program (Inputs H) Bool :=
  addressLane H (((position (Token H) Move).symm j).1.2.1)

theorem query_ok (hm : 0 < m) (e : Digits m) (v : Draw.Parameters m 0) (w : Bits (arity H))
    (j : Fin (arity H)) :
    (query H j).run (load H e v w) = (plan H hm (num e)).addressAt v j := by
  rw [query,addressLane_ok]
  exact (program_address (view H) move hm (num e) (decideAt H (num e)) v j).symm

private theorem check_degree {A : Type} [Finite A] (w : A → Pattern)
    (e a b : A → Bool) :
    (Program.checks (.table w) (.table e) (.table a) (.table b)).degree = 1 := by
  simp only [Program.checks,Program.five,Program.triple,Program.coarse,Program.wrapped,
    Program.degree,Program.site,Program.inc,Program.unitWord,Program.zeros,Program.plus]
  rfl

theorem checker_degree : (checker H).degree = 1 := by
  have h : (externalTest H).degree = 1 := check_degree (fun z : Inputs H => taps H z.1)
    (·.2.1) (·.2.2.1) (·.2.2.2)
  simp only [checker,Program.degree,h,max_self]

theorem checker_linear (n : ℕ) :
    (checker H).time n ≤ (checker H).coeff * (n+1) := by
  simpa only [checker_degree,pow_one] using (checker H).polynomial n

theorem address_degree (s : Spot) : (addressLane H s).degree = 1 := by
  cases s with
  | none => rfl
  | some j => fin_cases j <;> rfl

theorem query_linear (j : Fin (arity H)) (n : ℕ) :
    (query H j).time n ≤ (query H j).coeff * (n+1) := by
  simpa only [query,address_degree,pow_one] using (query H j).polynomial n

end LinearTest.Time

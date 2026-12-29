import Recovery.TimeFamily
import Recovery.TimeUniform
import Recovery.TimeBuffered

/-! # The padded arithmetic subroutine and the full physical verifier -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000
namespace LinearTest.Time.Structural
open Table8 Parity
open scoped Classical

variable {k : ℕ} (H : PolyGate.Poly k) {U : Type} [Fintype U]
    (A : Hon.System 8 (arity H) (Tokens H) U)

abbrev width := 2 * A.span templateWidth + 3

def maskProgram := masks H (A.le_span templateWidth) (Hon.Aux 8 (Tokens H) U)

variable (i : ℕ) (e : Digits (i.log2+1))

def subroutine (a : Draw.Parameters (i.log2+1) (0 + A.time)) (w : Bits (arity H)) :
    Runtime.Arithmetic (Hon.Native 8 (Tokens H) U) (i.log2+1) (arity H) (width H A) :=
  let x := load H e (Draw.discard A.time (instancePlan H i) a) w
  let y := (maskProgram H A).execute _ x
  (Program.contents y.1,y.2)

theorem subroutine_time (a : Draw.Parameters (i.log2+1) (0 + A.time)) (w : Bits (arity H)) :
    (subroutine H A i e a w).2 ≤ (maskProgram H A).coeff * (i.log2+1+1) := by
  simp only [subroutine,Program.execute_spec]
  exact masks_cost H _ _ _

theorem subroutine_ok (he : num e = (i : R (i.log2+1)))
    (a : Draw.Parameters (i.log2+1) (0 + A.time)) (w : Bits (arity H)) (d : Fin (i.log2+1)) :
    Encode.unbox ((subroutine H A i e a w).1 d) =
      Probe.arithmeticColumn (A.pad (machines H) i) d.val a w := by
  unfold Probe.arithmeticColumn
  rw [← Probe.plan_projection]
  exact masks_output H (A.le_span templateWidth) _ A.time (Nat.succ_pos _) e i he a w d

variable (p : ℕ) [Fact p.Prime]

abbrev tape := Runtime.tape (A.pad (machines H) i) p (width H A)

def run (z : tape H A i p) :=
  Runtime.execute (A.pad (machines H) i) anchor (structuralTable H A)
    (constant_width H A templateWidth) (subroutine H A i e) p none z

def bound (n : ℕ) :=
  maxCoeff*(n+1)^maxDegree + (maskProgram H A).coeff*(n+1) +
    4*(39*n+2*A.time+arity H+15+Encode.slots p)

theorem run_cost (z : tape H A i p) : (run H A i e p z).2 ≤ bound H A p (i.log2+1) := by
  have h := Runtime.execute_cost (A.pad (machines H) i) anchor (structuralTable H A)
    (constant_width H A templateWidth) (subroutine H A i e) p none z (maskProgram H A).coeff
    (subroutine_time H A i e)
  rw [padding A (machines H)] at h
  exact h

abbrev presentation := A.presentation (machines H) templateWidth

theorem scheme :
    (presentation H A).tests i = (A.pad (machines H) i).full anchor
      (Probe.internal (A.pad (machines H) i) (structuralTable H A)) := by
  have hn : (presentation H A).name i = anchor := funext (constant_name H A templateWidth i)
  have hv : (presentation H A).v i =
      Probe.internal (A.pad (machines H) i) (structuralTable H A) :=
    funext (constant_source H A templateWidth i)
  rw [Draw.Plan.Presentation.tests,hn,hv]

theorem run_exact (he : num e = (i : R (i.log2+1))) (z : tape H A i p)
    (hb : ∀ x, Test.Bounded (arity H) (width H A) ((presentation H A).tests i x)) :
    (run H A i e p z).1 = Encode.output p (Encode.alphabet (A.pad (machines H) i) p)
      ((presentation H A).tests i) ((presentation H A).y i) hb z :=
  Runtime.execute_eq (A.pad (machines H) i) anchor (structuralTable H A)
    (constant_width H A templateWidth) (subroutine H A i e) p none (subroutine_ok H A i e he)
    _ _ hb (scheme H A i) (A.mark _ _ _) z

end LinearTest.Time.Structural

import LinearTest.RunAverage
import LinearTest.RunBins

/-! # The executable four-coordinate tests of P B.2
A gate occurrence has its own three correction charts. The f, g and h
fields are evaluated at t, u and t+u. The same register data is used for
all appearances, including repeated inputs.
-/
namespace LinearTest.Run
open Valuation (Charts Reports)
open Registers (Gate)

structure Probe3 (M : ℕ) where
  f : ZMod M → CircleBin
  g : ZMod M → CircleBin
  h : ZMod M → CircleBin

structure Raw (M : ℕ) where
  W : Probe3 M
  a : LiftBin

structure Register (M : ℕ) extends Raw M where
  B : Charts M (Probe3 M)
  b : Charts M LiftBin

abbrev Corr (M : ℕ) := Charts M (Probe3 M)
variable {M : ℕ} [NeZero M]

def allB (l : List Bool) : Bool := l.all id

def probe3 (T : Probe3 M) (t u : ZMod M) :=
  approx (circ (T.h (t+u)) - circ (T.f t) - circ (T.g u))

def diff (T : Probe3 M) (b : LiftBin) (t : ZMod M) :=
  approx (circ (T.f (t+1)) - circ (T.f t) - lift b)

def slice (T : Probe3 M) (b : LiftBin) (t u : ZMod M) :=
  probe3 T t u && diff T b t

def regTest (P : Register M) (z : Root M M) :=
  let n := z.1.1
  let m := z.1.2
  let t := z.2.1
  let u := z.2.2
  allB [probe3 P.W t u, diff P.W P.a t,small (lift P.a),
    slice (P.B.x n) (P.b.x n) t u, slice (P.B.y m) (P.b.y m) t u,
    slice (P.B.s (n+m)) (P.b.s (n+m)) t u,
    approx (circ ((P.B.s (n+m)).f t) - circ ((P.B.x n).f t) - circ ((P.B.y m).f t)),
    approx (circ ((P.B.x (n+1)).f t) - circ ((P.B.x n).f t) - circ (P.W.f t))]

def unitTest (P : Register M) (z : Root M M) :=
  unit (lift P.a) && pin (circ (P.W.f z.2.1))

def sumCarry (P : Register M) (p : Pair M) :=
  nint (lift (P.b.x p.1) + lift (P.b.y p.2) - lift (P.b.s (p.1+p.2)))

def stepCarry (P : Register M) (n : ZMod M) :=
  nint (lift (P.b.x n) + lift P.a - lift (P.b.x (n+1)))

def reports (P R : Register M) : Reports M :=
  ⟨fun z => (sumCarry P z,sumCarry R z),fun n => (stepCarry P n,stepCarry R n)⟩

def multTest (U I J H : Register M) (Q : Corr M) (z : Root M M) :=
  let n := z.1.1
  let m := z.1.2
  let t := z.2.1
  let u := z.2.2
  allB [probe3 (Q.x n) t u,probe3 (Q.y m) t u,probe3 (Q.s (n+m)) t u,
    approx (circ ((Q.s (n+m)).f t) - circ ((Q.x n).f t) - circ ((Q.y m).f t) -
      (-sumCarry U z.1 * circ (H.W.f t) + sumCarry I z.1 * circ (J.W.f t))),
    approx (circ ((Q.x (n+1)).f t) - circ ((Q.x n).f t) -
      (-stepCarry U n * circ (H.W.f t) + stepCarry I n * circ (J.W.f t))),
    angle 40 (circ ((Q.x n).f (t+1)) - circ ((Q.x n).f t))]

variable {α : Type}

def gateTest (u : α) (P : α → Register M) (Q : Corr M) (g : Gate α) (z : Root M M) :=
  let t := z.2.1
  match g with
  | .zero i => approx (circ ((P i).W.f t))
  | .one i => approx (circ ((P i).W.f t) - circ ((P u).W.f t))
  | .eq i j => approx (circ ((P i).W.f t) - circ ((P j).W.f t))
  | .add i j h => approx (circ ((P h).W.f t) - (circ ((P i).W.f t) + circ ((P j).W.f t)))
  | .mul i j h => multTest (P u) (P i) (P j) (P h) Q z

def check [Fintype α] (u : α) (P : α → Register M) (C : List (Gate α))
    (Q : Fin C.length → Corr M) (z : Root M M) : Bool :=
  allB [decide (∀ i, regTest (P i) z = true),unitTest (P u) z,
    decide (∀ j : Fin C.length, gateTest u P (Q j) (C.get j) z = true)]

noncomputable section
def Probe3.read (T : Probe3 M) : GateFit.Triple M :=
  ⟨fun t => real (circ (T.f t)),fun t => real (circ (T.g t)),fun t => real (circ (T.h t))⟩

def Raw.read (A : Raw M) : InnerReadout.Raw M := (A.W.read,real (lift A.a))

def readCorr (Q : Corr M) : Charts M (GateFit.Triple M) :=
  ⟨fun n => (Q.x n).read,fun n => (Q.y n).read,fun n => (Q.s n).read⟩

def Register.read (P : Register M) : GateFit.Wire M :=
  ⟨P.W.read,real (lift P.a),readCorr P.B,
    ⟨fun n => real (lift (P.b.x n)),fun n => real (lift (P.b.y n)),fun n => real (lift (P.b.s n))⟩⟩

omit [NeZero M] in
theorem rounding (P R : Register M) :
    Carry.Rounding (reports P R) P.read.b R.read.b P.read.a R.read.a := by
  have hs (T : Register M) (p : Pair M) : Carry.Rounded
      (Valuation.sumCarry T.read.b p.1 p.2) (sumCarry T p) := by
    unfold sumCarry
    simpa only [real_sub,real_add] using nearest
      (lift (T.b.x p.1) + lift (T.b.y p.2) - lift (T.b.s (p.1+p.2)))
  have ht (T : Register M) (n : ZMod M) : Carry.Rounded
      (Valuation.stepCarry T.read.b T.read.a n) (stepCarry T n) := by
    unfold stepCarry
    simpa only [real_sub,real_add] using nearest
      (lift (T.b.x n) + lift T.a - lift (T.b.x (n+1)))
  exact ⟨hs P,hs R,ht P,ht R⟩

theorem allB_spec {l : List Bool} {b : Bool} (h : allB l) (hb : b ∈ l) : b := by
  exact List.all_eq_true.mp h b hb

end
end LinearTest.Run

import Driver
import Lookup
import Protocol

/-!
# Source clock, expression evaluation and all representative searches

Every indexed verifier admits a single finite program in this mixed
stack and digit model. No abstract game, witness or renaming is consulted
by `Program.count`, `Program.draw`, `Program.port` or `Program.record`.
The total cost includes recomputing each local record inside each scan.
-/

noncomputable section
namespace PZK.Binary
open LinearTest

structure Program where
  tape : Clock
  driver : Driver
  table : Table

namespace Program
variable (P : Program)

def bits (x : Word) := (P.tape.read x 0 0).length + 8
def count (x : Word) := 2 ^ P.bits x
def record (x : Word) (j : ℕ) := P.driver.execute P.table x j

def names (x : Word) : Reader := fun j =>
  ((P.record x j).name, P.driver.time P.table x j)

def labels (x : Word) : Reader := fun i =>
  ((P.record x (i/4)).label ⟨i%4,Nat.mod_lt _ (by decide)⟩, P.driver.time P.table x (i/4))

def draw (x : Word) (j : ℕ) := (scan (P.names x) j (P.count x)).1
def port (x : Word) (j a : ℕ) := (scan (P.labels x) (4*j+a) (4*P.count x)).1

/-- The initial powers-of-two list can be constructed by successive
doubling. We allow a linear pass over each list cell at every tape digit. -/
def overhead (x : Word) :=
  8 * (P.tape.fuel x + x.length + 10) * (P.count x + 1)

def time (x : Word) := P.overhead x + allCharges (P.names x) (P.labels x) (P.count x)

structure Correct (S : Word → Canon.Sampler) : Prop where
  tape : ∀ x, P.bits x = (S x).tape
  row : ∀ x (t : Fin (S x).tape → Bool),
    P.draw x (Flat.bitsEquiv _ t).val = ((S x).game.draw t).val
  col : ∀ x (r : Fin (S x).game.rows) (i : Fin ((S x).game.arity r)),
    P.port x r.val i.val = ((S x).game.port r i).val
  single : ∀ x j, (P.record x j).single = (S x).single j
  rhs : ∀ x j, (P.record x j).rhs = (S x).rhs j

private theorem correct {F : Family} (I : Indexed F) (d : Driver) (m : Clock)
    (ht : ∀ x, (m.read x 0 0).length = (I.base x).tape)
    (he : ∀ x j, d.execute I.table x j = readRow I.table (I.base x) (I.width x) j) :
    (Program.mk m d I.table).Correct I.sampler := by
  let A : Program := ⟨m,d,I.table⟩
  have hc (x : Word) : A.bits x = (I.sampler x).tape := by
    rw [(I.compile x).tape,← ht]; rfl
  have eq (x : Word) (j : ℕ) : A.record x j = readRow I.table (I.base x) (I.width x) j :=
    he x j
  have hn (x : Word) : (fun i => [(A.names x i).1]) = (I.sampler x).name :=
    funext fun i => (congrArg (fun p : Record => [p.name]) (eq x i)).trans
      ((I.compile x).name i).symm
  have hl (x : Word) : (fun i => [(A.labels x i).1]) = (I.sampler x).pairs := by
    funext i
    simp only [labels,eq,Canon.Sampler.pairs,(I.compile x).label,Nat.mod_mod]
  change A.Correct _
  refine ⟨hc,fun x t => ?_,fun x r i => ?_,fun x j => ?_,fun x j => ?_⟩
  · rw [draw,scan_rep,hn,count,hc]
    rfl
  · rw [port,scan_rep,hl,count,hc]
    rfl
  · rw [eq,(I.compile x).single]
  · rw [eq,(I.compile x).rhs]

private theorem bounded_mul {f g : Word → ℕ} (hf : Bounded f) (hg : Bounded g) :
    Bounded (fun x => f x * g x) := by
  obtain ⟨C,d,hf⟩ := hf
  obtain ⟨K,e,hg⟩ := hg
  refine ⟨C*K,d+e,fun x => ?_⟩
  rw [pow_add]
  exact (Nat.mul_le_mul (hf x) (hg x)).trans_eq (by ring)

private theorem bounded_overhead (h : Bounded P.count) : Bounded P.overhead := by
  have hx : Bounded (fun x => x.length) := ⟨1,1,fun _ => by simp⟩
  have hc (k : ℕ) : Bounded (fun _ => k) := ⟨k,0,fun _ => by simp⟩
  exact bounded_mul (((P.tape.bounded.add hx).add (hc 10)).scale 8) (h.add (hc 1))

end Program

/-- The same program works for all inputs. Each representative scan covers
the full set of possible row tapes or the full set of tape-port pairs. -/
theorem indexed_time {F : Family} (I : Indexed F) :
    ∃ (P : Program) (C D : ℕ), P.Correct I.sampler ∧
      ∀ x, P.time x ≤ C*(x.length+1)^D := by
  obtain ⟨d,K,k,_,he⟩ := polynomial_driver I.uniform I.table I.width
  obtain ⟨f,⟨M,a,b,e⟩,hf⟩ := I.uniform.tape
  let m : Clock := ⟨M,a,b⟩
  let P : Program := ⟨m,d,I.table⟩
  have ht (x : Word) : (m.read x 0 0).length = (I.base x).tape :=
    (congrArg List.length (e x 0 0)).trans (hf x)
  have ok : P.Correct I.sampler := Program.correct I d m ht (fun x j => (he x j).1)
  have hn : Bounded P.count := by
    obtain ⟨C,D,hn⟩ := I.poly
    exact ⟨C,D,fun x => by rw [Program.count,ok.tape]; exact hn x⟩
  have hs : Bounded (fun x => allCharges (P.names x) (P.labels x) (P.count x)) := by
    apply charge_polynomial (N := P.count) (M := fun x => K*(x.length+1)^k)
      _ hn ⟨K,k,fun _ => le_rfl⟩
    intro x
    apply allCharges_le
    · exact fun j => ⟨(he x j).2.1,((he x j).2.2 0).2⟩
    · exact fun j => ⟨(he x (j/4)).2.1,((he x (j/4)).2.2 ⟨j%4,Nat.mod_lt _ (by decide)⟩).1⟩
  obtain ⟨C,D,h⟩ := (P.bounded_overhead hn).add hs
  exact ⟨P,C,D,ok,h⟩

end PZK.Binary

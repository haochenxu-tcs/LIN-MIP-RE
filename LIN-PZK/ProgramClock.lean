import PublicProgram
import TapeRecordsEquality

/-!
# A single clock for the physical verifier and simulator

The input machines are charged for their full clocks. Each read is
charged for counting the tapes, producing a typed record and comparing
the name, including a rewind. The algorithm can build the table of
all public representatives once per invocation. Its size is polynomial
even before duplicates are removed. The final operations involve
one row, at most four ports, a parity check or the three-coin rule.
-/
noncomputable section
namespace PZK.Compiled.Program
open LinearTest Parity Game Input Input.Index Input.Transducer Nat.Partrec
  Finset Simulation Binary
open scoped Classical BigOperators
local instance : Fintype template.Token := template.finite_token
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 650000
set_option Elab.async false
attribute [local irreducible] Hon.System.time Hon.System.span Hon.Generate.concrete
  Hon.Generate.directionMap

variable (V : Compiled.Program)

def readBits (x : Word) : ℕ :=
  (V.params.prepass (V.input x)).1 + TestCost.extra V.params.p (Index.width * 101)
    (IndexedTape.Plan.length V.params.p (Dummy.size V.params.system))

theorem readBits_eq (x : Word) : V.readBits x = V.base x :=
  V.params.requested_bits _

def load (x : Word) : ℕ :=
  PolyStack.budget (Transducer.program V.code).clock 1 x +
  PolyStack.budget (unary (3 * sizeOf V.code + 13)).clock 1 x +
  (Work.levels (V.input x).m (V.input x).m).charge

def readTime (x : Word) (z : Bits (V.base x)) :=
  (V.params.prepass (V.input x)).2 + (V.params.record (V.input x) z).2

/-- The worst read time is used in the analysis only. No timing oracle is
needed to build the search tables. -/
def worst (x : Word) := univ.sup (V.readTime x)
def unitCost (x : Word) := V.worst x + TapeRecord.Equality.price (V.base x)

theorem read_le (x : Word) (z : Bits (V.base x)) :
    V.readTime x z + TapeRecord.Equality.price (V.base x) ≤ V.unitCost x :=
  Nat.add_le_add_right (le_sup (f:=V.readTime x) (mem_univ z)) _

theorem comparison_le (x : Word) (j : ℕ) :
    TapeRecord.runtime (V.row x) (V.worst x) j +
      TapeRecord.Equality.comparisons (p:=V.params.p)
        (t:=V.params.fixed.compressed (V.input x)) (n:=Index.width*101)
        (L:=IndexedTape.Plan.length V.params.p (Dummy.size V.params.system)) (V.row x) j ≤
    TapeRecord.runtime (V.row x) (V.unitCost x) j :=
  TapeRecord.Equality.runtime_le (V.row x) _ _

theorem count_bound : Bounded (fun x => 2^(V.base x)) :=
  V.params.count_bounded V.code

theorem unit_bound : Bounded V.unitCost := by
  have ht : Bounded V.base := V.count_bound.below fun _ => Nat.lt_two_pow_self.le
  have hw : Bounded V.worst := by
    obtain ⟨C,D,h⟩ := V.params.total V.code
    exact ⟨C,D,fun x => Finset.sup_le fun z _ => h x z⟩
  exact hw.add ((ht.add (Bounded.scalar 2)).scale 2)

theorem size_bound : Bounded (fun x => (V.input x).m) :=
  (Budget.size_bound V.code).below (fun _ => Nat.le_succ _)

theorem load_bound : Bounded V.load := by
  have hm := V.size_bound
  have hs : Bounded (fun x => (Work.levels (V.input x).m (V.input x).m).steps) :=
    (((hm.add (Bounded.scalar 1)).pow 2).scale 64).below (fun _ => Work.levels_steps _ _)
  have hw : Bounded (fun x => (Work.levels (V.input x).m (V.input x).m).width) :=
    (((hm.add hm).add (Bounded.scalar 1)).scale 64).below (fun _ => Work.levels_width _ _)
  have hb (c : ℕ) : Bounded (PolyStack.budget c 1) := ⟨c,1,fun _ => le_rfl⟩
  exact ((hb (Transducer.program V.code).clock).add (hb (unary (3*sizeOf V.code+13)).clock)).add
    (hs.mul ((hw.add (Bounded.scalar 1)).pow 2))

def tableTime (x : Word) := TapeRecord.total (V.row x) (V.unitCost x)

theorem table_bound : Bounded V.tableTime := by
  obtain ⟨C,D,h⟩ := TapeRecord.total_poly V.count_bound V.unit_bound
  exact ⟨C,D,fun x => h x _ _ (V.row x)⟩

/-- Charge for passing through the public table, bit I/O and local
control. An entire pass per public bit is allowed. Each name, tape
and counter fits in at most the number of table positions plus one.
The answer and coin registers have constant size. -/
def finishTime (x : Word) : ℕ := 256 * (2^(V.base x+10) + (V.input x).m + 1)^3

def work (x : Word) := V.load x + V.unitCost x + V.tableTime x + V.finishTime x

theorem polynomial : Bounded V.work := by
  have hn : Bounded (fun x => 2^(V.base x+10)) := by
    simp only [pow_add,mul_comm _ (2^10)]
    exact V.count_bound.scale (2^10)
  exact ((V.load_bound.add V.unit_bound).add V.table_bound).add
    ((((hn.add V.size_bound).add (Bounded.scalar 1)).pow 3).scale 256)

structure Clocked : Prop where
  input : LinearInput V.input
  level : ∀ x, (Work.levels (V.input x).m (V.input x).m).out + 1 =
    Address.level (V.input x).m
  count : ∀ x, V.readBits x = V.base x
  reads : ∀ x z, V.readTime x z + TapeRecord.Equality.price (V.base x) ≤ V.unitCost x
  records : ∀ x, V.row x = V.params.emitted V.code x
  time : ∃ C D : ℕ, ∀ x : Word, V.work x ≤ C * (x.length+1)^D

theorem clocked : V.Clocked :=
  ⟨V.input_linear,fun _ => Work.levels_correct _,V.readBits_eq,V.read_le,V.row_eq,V.polynomial⟩

end PZK.Compiled.Program

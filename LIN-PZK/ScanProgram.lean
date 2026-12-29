import ScanPublic
import ScanCost
import ScanEffective
import Advance.ClassScan

/-!
## Using the scanner of the uploaded reference

A finite-control stream and the column scanner are followed by a
constant table lookup. This implementation only uses the emitted record.
All query lengths and clock bounds below are for the actual input x.
-/
noncomputable section
namespace PZK.Stream
open LinearTest Canon Game Time.Clock Language Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 16384
set_option Elab.async false

def arity (s : SnapshotCode) : ℕ := if s.2.1 then 1 else 4

def choosePlan (s : SnapshotCode) (slot : Fin 256) : Plan :=
  plans ⟨arity s,by unfold arity; split <;> decide⟩ s.2.2.1 slot

def colBits (s : SnapshotCode) (i : Fin 4) :=
  if i.val < arity s then ScanDigits.bits (s.2.2.2 i) else []

def evalField (s : SnapshotCode) (slot : Fin 256) (i : Field) : Run :=
  calcBits (ScanDigits.bits s.1) (colBits s) (field (choosePlan s slot) i)

def finish (s : SnapshotCode) (slot : Fin 256) : Record × ℕ :=
  let p := choosePlan s slot
  let row := evalField s slot
  (⟨val (row none).out,fun i => val (row (some i)).out,p.single,p.rhs⟩,
   (16 + 4 * ((ScanDigits.bits s.1).length + ∑ i, (colBits s i).length)) + ∑ i, (row i).ticks)

private theorem finish_eq (S : Sampler) (j : ℕ) (hj : j < 2^(S.tape+8)) :
    finish (S.record (fun i => Flat.bits (j/256) i.val)) ⟨j%256,Nat.mod_lt _ (by decide)⟩ =
      (run S j,ScanGame.cost S j) := by
  have hk : j / 256 < 2^S.tape := by
    rw [pow_add,show (2:ℕ)^8 = 256 by decide] at hj
    omega
  have hv : (Flat.bitsEquiv S.tape (fun i => Flat.bits (j/256) i.val)).val = j / 256 :=
    congrArg Fin.val ((Flat.bitsEquiv S.tape).apply_symm_apply ⟨_,hk⟩)
  simp only [Sampler.record,hv,run,← ScanGame.outRecord_eq]
  rfl

variable {G : PZK.Family} (S : Scans G)
attribute [local instance] Scans.hp Scans.fi

def execute (x : PZK.Word) (j : ℕ) : Option Record × ℕ :=
  let q := runScanner S.q S.T S.K x (Flat.bits (j/256))
  match q.1 with
  | none => (none,q.2)
  | some s =>
    let y := finish s ⟨j%256,Nat.mod_lt _ (by decide)⟩
    (some y.1,q.2+y.2)

theorem exec_eq (x : PZK.Word) (j : ℕ) (hj : j < 2^((S.rows x).tape+8)) :
    execute S x j =
      (some (run (S.rows x) j),(runScanner S.q S.T S.K x (Flat.bits (j/256))).2 +
        ScanGame.cost (S.rows x) j) := by
  unfold execute
  dsimp only
  rw [(S.polynomial x (Flat.bits (j/256))).1]
  simp only [finish_eq _ _ hj]

/-- The row is communicated as five self-delimiting numbers and two bits.
A natural written in unary-length-prefixed binary uses 2 size + 1 bits. -/
def rowLength (r : Record) : ℕ :=
  2 + (2*r.name.size+1) + ∑ i, (2*(r.label i).size+1)

def communication (r : Record) (u : ℕ) := max (rowLength r) (2*u.size+1)

theorem program_bounds :
    ∃ A C D : ℕ, ∀ x : PZK.Word,
      (S.rows x).tape + 10 ≤ A * (x.length+1) ∧
      ∀ j : ℕ, j < 2^((S.rows x).tape+8) →
      (execute S x j).1 = some (run (S.rows x) j) ∧
      (execute S x j).2 ≤ C * (x.length+1)^D ∧
      ∀ i, communication (run (S.rows x) j) ((run (S.rows x) j).label i) ≤ A*(x.length+1) := by
  obtain ⟨c,a,hsize⟩ := S.linearSize
  obtain ⟨k,hk⟩ := ScanGame.costed c a
  refine ⟨c+10+10*k+7,scannerCoeff S.q S.K+k,sampleDegree S.q+2,fun x => ?_⟩
  obtain ⟨ht,hb⟩ := hsize x
  constructor
  · rw [add_mul,add_mul,add_mul]
    omega
  intro j hj
  obtain ⟨hr,hx,hy⟩ := hb (j/256)
  obtain ⟨hn,hl,hc⟩ := hk (S.rows x) x.length j hr hx (fun i => hy i.val)
  rw [exec_eq S x j hj]
  refine ⟨rfl,?_,fun i => ?_⟩
  · rw [add_mul]
    refine Nat.add_le_add ((S.polynomial x _).2.trans (Nat.mul_le_mul_left _ ?_))
      (hc.trans (Nat.mul_le_mul_left _ ?_))
    all_goals apply Nat.pow_le_pow_right (Nat.succ_pos _); omega
  · have hb' : ∑ i, (2*((run (S.rows x) j).label i).size+1) ≤
        4*(2*(k*(x.length+1))+1) := by
      simpa using Finset.sum_le_sum (s := Finset.univ)
        (fun i _ => Nat.add_le_add_right (Nat.mul_le_mul_left 2 (hl i)) 1)
    change (run (S.rows x) j).name.size ≤ _ at hn
    have hi : ((run (S.rows x) j).label i).size ≤ _ := hl i
    unfold communication rowLength
    rw [add_mul,add_mul,add_mul, mul_assoc 10 k]
    omega

def outputs (x : PZK.Word) := output (S.rows x)

theorem effective : Canon.Renumbered (outputs S) := ScanGame.renumbered S.effective

end PZK.Stream

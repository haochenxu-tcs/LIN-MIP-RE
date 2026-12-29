import Advance.ScannerPrimrec

/-! Four runs on the same random tape followed by one finite output
conversion. Pairing explicitly pays for the input copies and joins.
The output is five tracks over fixed finite alphabets, and two bits
read in the first column. -/
noncomputable section
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1300000
namespace LinearTest.Time.Clock
open Parity Names Encode
open scoped Classical
variable {A B T V : Type} {m b : ℕ}

def fourScans [Finite B] (f : Fin 4 → Program A B) : Program A (Fin 4 → B) :=
  (((f 0).both (f 1)).both ((f 2).both (f 3))).seq
    (.table fun a => ![a.1.1,a.1.2,a.2.1,a.2.2])

theorem fourScans_eval [Finite B] (f : Fin 4 → Program A B) (x : Bus A m) (i : Fin m) :
    (fourScans f).eval m x i = fun j => (f j).eval m x i := by
  funext j
  fin_cases j <;> rfl

theorem fourScans_time [Finite B] (f : Fin 4 → Program A B) (m : ℕ) :
    (fourScans f).time m =
      (f 0).time m + (f 1).time m + (f 2).time m + (f 3).time m + 7*Program.pass m := by
  simp only [fourScans,Program.time]
  omega

abbrev ScanCol (T V : Type) [Fintype T] [Fintype V] (b : ℕ) :=
  Fin (Fintype.card (AKey T b)) × Bool × Bool × (Fin 4 → Fin (Fintype.card (Option V)))

variable [Fintype T] [Fintype V]

def packCol (x : Fin 4 → Msg T V b) : ScanCol T V b :=
  (Fintype.equivFin _ (x 0).1,(x 0).2.2.1,(x 0).2.2.2.1,
    fun j => Fintype.equivFin _ (x j).2.1)

def viewScan (hm : 0 < m) (x : Bus (ScanCol T V b) m) : SnapshotCode :=
  (List.ofFn fun i => (x i).1.val,(x ⟨0,hm⟩).2.1,(x ⟨0,hm⟩).2.2.1,
    fun j => List.ofFn fun i => ((x i).2.2.2 j).val)

theorem packCol_ok (hm : 0 < m) (y : Fin 4 → Bus (Msg T V b) m) :
    viewScan (T:=T) (V:=V) (b:=b) hm (fun i => packCol (fun j => y j i)) =
      encodeSnapshot (gather hm y) := rfl

def fourOutput (f : Fin 4 → Program A (Msg T V b)) : Program A (ScanCol T V b) :=
  (fourScans f).seq (.table packCol)

theorem fourOutput_eval (f : Fin 4 → Program A (Msg T V b)) (hm : 0 < m) (x : Bus A m) :
    viewScan (T:=T) (V:=V) (b:=b) hm ((fourOutput f).eval m x) =
      encodeSnapshot (gather hm (fun j => (f j).eval m x)) := by
  change viewScan (T:=T) (V:=V) (b:=b) hm (fun i => packCol ((fourScans f).eval m x i)) = _
  simp only [fourScans_eval]
  rfl

theorem fourOutput_time (f : Fin 4 → Program A (Msg T V b)) (m : ℕ) :
    (fourOutput f).time m =
      (f 0).time m + (f 1).time m + (f 2).time m + (f 3).time m + 8*Program.pass m := by
  simp only [fourOutput,Program.time,fourScans_time]
  omega

end LinearTest.Time.Clock

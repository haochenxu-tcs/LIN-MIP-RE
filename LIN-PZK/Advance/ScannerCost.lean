import Advance.ScannerProgram

/-! A single polynomial bound for the complete four-query scan. The clock
charges all the random bits once. Each of the four branches includes a
receive pass, an incidence reset, the device, and a delivery pass. -/
noncomputable section
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1400000
namespace LinearTest.Time.Clock
open Parity Names Encode
open scoped Classical
variable {m p t k b L : ℕ} [Fact p.Prime] {I : Type} [Fintype I]
    (q : Device p t k L b I)

def sampleProgram := fourOutput (fun j => deliver p (ask p q j))

def sampleRun (d : Digits m) (hm : 0 < m) (z : Bits (count m t k (slots p) b)) :
    SnapshotCode × ℕ :=
  let y := (sampleProgram q).execute m (sourceTape d z)
  (viewScan (T:=NameCol t k (slots p))
    (V:=VarSym (I ⊕ Cell) (NameCol t k (slots p)) p k L) (b:=b) hm (Program.contents y.1),
    count m t k (slots p) b + y.2)

theorem sampleRun_correct (d : Digits m) (hm : 0 < m)
    (z : Bits (count m t k (slots p) b)) :
    (sampleRun q d hm z).1 = encodeSnapshot (snapshot q d hm z) := by
  have h (j : Fin 4) :
      (deliver p (ask p q j)).eval m (sourceTape d z) =
        query p q d (random m t k (slots p) b z) j := by
    simpa only [communicate,Program.execute_spec,Program.buffer_eq,query]
      using communicate_eq p (ask p q j) d z
  simp only [sampleRun,sampleProgram,Program.execute_spec,Program.buffer_eq,
    fourOutput_eval,h,snapshot]

theorem sampleProgram_time (m : ℕ) :
    (sampleProgram q).time m = 4*(deliver p q).time m + 12*Program.pass m := by
  simp only [sampleProgram,fourOutput_time,deliver,ask,reset,Program.time]
  omega

theorem sampleRun_exact (d : Digits m) (hm : 0 < m)
    (z : Bits (count m t k (slots p) b)) :
    (sampleRun q d hm z).2 =
      count m t k (slots p) b + 4*(deliver p q).time m + 12*Program.pass m := by
  simp only [sampleRun,Program.execute_spec,sampleProgram_time,Nat.add_assoc]

def sampleCoeff := extra t k (slots p) b + 39 + (sampleProgram q).coeff

def sampleDegree := (sampleProgram q).degree

def sampleBudget (n : ℕ) := sampleCoeff q * (n+1)^sampleDegree q

theorem sampleBudget_bound (n : ℕ) :
    count n t k (slots p) b + (sampleProgram q).time n ≤ sampleBudget q n := by
  let a := extra t k (slots p) b
  let u := (sampleProgram q).degree
  have h : n+1 ≤ (n+1)^u := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right (n:=n+1) (Nat.succ_pos _)
      (show 1 ≤ u from (sampleProgram q).positive)
  have ht : count n t k (slots p) b ≤ (a+39) * (n+1)^u := by
    refine Nat.le_trans ?_ (Nat.mul_le_mul_left (a+39) h)
    change a+n*39 ≤ _
    rw [Nat.add_mul,Nat.mul_succ a n]
    omega
  unfold sampleBudget sampleCoeff sampleDegree
  rw [Nat.add_mul]
  exact Nat.add_le_add ht ((sampleProgram q).polynomial n)

theorem sampleRun_cost (d : Digits m) (hm : 0 < m)
    (z : Bits (count m t k (slots p) b)) {n : ℕ} (hn : m ≤ n) :
    (sampleRun q d hm z).2 ≤ sampleBudget q n := by
  simp only [sampleRun,Program.execute_spec]
  exact (sampleBudget_bound q m).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.succ_le_succ hn) _))

end LinearTest.Time.Clock

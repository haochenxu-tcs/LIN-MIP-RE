import Advance.ScannerCost

/-! End-to-end execution on the emitted word. The scanning program has no
access to the numerical index or a halting witness. Its random input is
read only on the prefix determined by the length of the emitted word. -/
noncomputable section
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1300000
namespace LinearTest.Time.Clock
open Parity Encode Structural
open scoped Classical
variable {m p t k b L : ℕ} [Fact p.Prime] {I : Type} [Fintype I]
    (q : Device p t k L b I)

def feedScanner (w : Word) (r : ℕ → Bool) : Option SnapshotCode × ℕ :=
  if h : 0 < w.length then
    let y := sampleRun q (Time.unpack w) h (fun i => r i.val)
    (some y.1,y.2)
  else (none,0)

theorem feedScanner_digits (d : Digits m) (hm : 0 < m) (r : ℕ → Bool) :
    feedScanner q (List.ofFn d) r =
      let y := sampleRun q d hm (fun i => r i.val)
      (some y.1,y.2) := by
  generalize hw : List.ofFn d = w
  have hn : m = w.length := by rw [← hw,List.length_ofFn]
  subst m
  have hd : d = Time.unpack w := by
    funext i
    have h := congrArg (fun l => l[i.val]?) hw
    simpa [Time.unpack,List.getElem?_eq_getElem i.isLt] using h
  rw [hd,feedScanner,dif_pos hm]

def runScanner (T : Stream) (K : ℕ) (x : Word) (r : ℕ → Bool) : Option SnapshotCode × ℕ :=
  let fuel := K+2+61*x.length
  match T.eval fuel x with
  | none => (none,fuel)
  | some (w,_) =>
    let y := feedScanner q w r
    (y.1,fuel+y.2)

theorem runScanner_exact {T : Stream} {K i : ℕ} {x y : Word}
    (hT : T.eval (K+2+61*x.length) x = some (number i,y)) (r : ℕ → Bool) :
    let v := sampleRun q (digits i) (Nat.succ_pos _) (fun j => r j.val)
    (runScanner q T K x r).1 = some v.1 ∧
    (runScanner q T K x r).2 = K+2+61*x.length + v.2 := by
  have h : feedScanner q (number i) r =
      let v := sampleRun q (digits i) (Nat.succ_pos _) (fun j => r j.val)
      (some v.1,v.2) := by
    rw [← digits_list i]
    exact feedScanner_digits q (digits i) (Nat.succ_pos _) r
  simp only [runScanner,hT,h,and_self]

def scannerCoeff (K : ℕ) := K+63 + sampleCoeff q * (K+61)^sampleDegree q

theorem scannerBudget_bound (K n : ℕ) :
    K+2+61*n + sampleBudget q (K+60*n) ≤ scannerCoeff q K * (n+1)^sampleDegree q := by
  have hu : n+1 ≤ (n+1)^sampleDegree q := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right (n:=n+1) (Nat.succ_pos _)
      (show 1 ≤ sampleDegree q from (sampleProgram q).positive)
  have h1 : K+2+61*n ≤ (K+63) * (n+1)^sampleDegree q := by
    refine Nat.le_trans ?_ (Nat.mul_le_mul_left _ hu)
    rw [Nat.add_mul,Nat.mul_succ K n]
    omega
  have h2 : K+60*n+1 ≤ (K+61)*(n+1) := by
    rw [Nat.add_mul,Nat.mul_succ K n]
    omega
  unfold scannerCoeff sampleBudget
  rw [Nat.add_mul,Nat.mul_assoc,← Nat.mul_pow]
  exact Nat.add_le_add h1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 _))

theorem runScanner_ok {T : Stream} {K i : ℕ} {x y : Word}
    (hT : T.eval (K+2+61*x.length) x = some (number i,y))
    (hlen : i.log2+1 ≤ K+60*x.length) (r : ℕ → Bool) :
    (runScanner q T K x r).1 =
      some (encodeSnapshot (snapshot q (digits i) (Nat.succ_pos _) (fun j => r j.val))) ∧
    (runScanner q T K x r).2 ≤ scannerCoeff q K * (x.length+1)^sampleDegree q := by
  obtain ⟨ho,ht⟩ := runScanner_exact q hT r
  refine ⟨ho.trans (congrArg some (sampleRun_correct q _ _ _)),?_⟩
  rw [ht]
  exact (Nat.add_le_add_left (sampleRun_cost q _ _ _ hlen) _).trans
    (scannerBudget_bound q K x.length)

theorem runScanner_pr {T : Stream} {K : ℕ} {e M : Word → ℕ} (he : Primrec e)
    (hT : ∀ x, T.eval (K+2+61*x.length) x = some (number (e x),number (M x))) :
    Primrec₂ (fun x : Word => fun r : ℕ => (runScanner q T K x (Flat.bits r)).1) := by
  refine Primrec₂.mk (((Primrec₂.option_some_iff.mpr (snapshot_pr q e he)).comp Primrec.fst Primrec.snd).of_eq ?_)
  intro a
  exact ((runScanner_exact q (hT a.1) (Flat.bits a.2)).1.trans
    (congrArg some (sampleRun_correct q _ _ _))).symm

end LinearTest.Time.Clock

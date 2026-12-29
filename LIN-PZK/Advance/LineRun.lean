import Advance.LineBound
import Advance.LineEffective
import Advance.ScannerCost

/-! # Direct scan time for the row and all four port names of a canonical sampler -/
noncomputable section
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 450000

namespace LinearTest.Canon.Sampler

def record (S : Canon.Sampler) (z : Fin S.tape → Bool) : Time.Clock.SnapshotCode :=
  let r := (Flat.bitsEquiv S.tape z).val
  (S.name r,S.single r,S.rhs r,fun j => S.label r j.val)

end LinearTest.Canon.Sampler

namespace LinearTest.Time.Clock
open Parity Names Encode Structural
open scoped Classical

variable {p t k L b : ℕ} [Fact p.Prime] {I : Type} [Fintype I]
    (q : Device p t k L b I) (i : ℕ) (h : ValidScanner q i)

theorem scanner_sample (z : Bits (scanTape p t k b i)) :
    (sampleRun q (digits i) (Nat.succ_pos _) z).1 = (scanner q i h).record z := by
  exact (sampleRun_correct q (digits i) (Nat.succ_pos _) z).trans
    (Prod.ext (scanner_name q i h z).symm (Prod.ext (scanner_single q i h z).symm
      (Prod.ext (scanner_rhs q i h z).symm (funext fun a => (scanner_label_fin q i h z a).symm))))

theorem scanner_sample_time (z : Bits (scanTape p t k b i))
    {n : ℕ} (hn : i.log2 + 1 ≤ n) :
    (sampleRun q (digits i) (Nat.succ_pos _) z).1 = (scanner q i h).record z ∧
    (sampleRun q (digits i) (Nat.succ_pos _) z).2 ≤ sampleCoeff q * (n+1)^sampleDegree q :=
  ⟨scanner_sample q i h z,sampleRun_cost q _ _ _ hn⟩

theorem scanner_timed (e : List Bool → ℕ) (he : Primrec e) (h : ∀ x, ValidScanner q (e x))
    {K : ℕ} (hk : ∀ x, (e x).log2+1 ≤ K + 60*x.length) :
    Canon.Effective (fun x => scanner q (e x) (h x)) ∧
    ∀ x, ∀ z : Bits (scanTape p t k b (e x)),
      (sampleRun q (digits (e x)) (Nat.succ_pos _) z).1 =
        (scanner q (e x) (h x)).record z ∧
      (sampleRun q (digits (e x)) (Nat.succ_pos _) z).2 ≤
        sampleCoeff q * (K + 60*x.length + 1)^sampleDegree q :=
  ⟨scanner_effective q e he h,fun x z => scanner_sample_time q (e x) (h x) z (hk x)⟩

end LinearTest.Time.Clock

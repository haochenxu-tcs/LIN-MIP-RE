import Advance.LineRun
import Advance.ScannerStream

/-! # The concrete finite-control stream followed by a canonical row scan

Only the prefix of random bits prescribed by the output code width is
needed. The bound includes every transition paid for by the stream. -/
noncomputable section
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 450000
namespace LinearTest.Time.Clock
open Parity Names Encode Structural
open scoped Classical

variable {p t k L b : ℕ} [Fact p.Prime] {I : Type} [Fintype I]
    (q : Device p t k L b I) {T : Stream} {K : ℕ} {e M : Word → ℕ}
    (h : ∀ x, ValidScanner q (e x))
    (hT : ∀ x, T.eval (K+2+61*x.length) x = some (number (e x),number (M x)))
    (hlen : ∀ x, (e x).log2+1 ≤ K+60*x.length)

include hT hlen

theorem scanner_stream (x : Word) (r : ℕ → Bool) :
    (runScanner q T K x r).1 = some ((scanner q (e x) (h x)).record (fun j => r j.val)) ∧
    (runScanner q T K x r).2 ≤ scannerCoeff q K * (x.length+1)^sampleDegree q :=
  ⟨(runScanner_exact q (hT x) r).1.trans
     (congrArg some (scanner_sample q (e x) (h x) (fun j => r j.val))),
   (runScanner_ok q (hT x) (hlen x) r).2⟩

theorem scanner_stream_nat (x : Word) (r : ℕ) :
    (runScanner q T K x (Flat.bits r)).1 =
      some ((scanner q (e x) (h x)).record (fun j => Flat.bits r j.val)) ∧
    (runScanner q T K x (Flat.bits r)).2 ≤ scannerCoeff q K * (x.length+1)^sampleDegree q :=
  scanner_stream q h hT hlen x (Flat.bits r)

end LinearTest.Time.Clock

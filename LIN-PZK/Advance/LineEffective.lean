import Advance.LineSampler
import Advance.ScannerPrimrec

/-! # Effectivity of the sampler on the unrestricted numeric row and port domains -/
noncomputable section
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 500000
namespace LinearTest.Time.Clock
open Parity Names Encode Primrec
open scoped Classical

variable {p t k L b : ℕ} [Fact p.Prime] {I : Type} [Fintype I]

theorem scanner_effective (q : Device p t k L b I) (e : List Bool → ℕ)
    (he : Primrec e) (h : ∀ x, ValidScanner q (e x)) :
    Canon.Effective (fun x => scanner q (e x) (h x)) := by
  have hp := snapshot_pr q e he
  refine ⟨(scanTape_pr p t k b).comp he,?_,?_,?_,?_⟩
  · exact (snapshot_row_pr q e he).comp fst snd
  · exact fin_app.comp (snd.comp (snd.comp (snd.comp (hp.comp fst (fst.comp snd)))))
      (columnIndex_pr.comp (snd.comp snd))
  · exact (snapshot_single_pr q e he).comp fst snd
  · exact (snapshot_rhs_pr q e he).comp fst snd

end LinearTest.Time.Clock

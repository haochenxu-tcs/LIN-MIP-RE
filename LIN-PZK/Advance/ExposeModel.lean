import Advance.ExposePublic
import Advance.LineSampler
import Advance.CanonModels

/-! # Encoding a public row preserves all semantic comparisons -/
noncomputable section
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 450000
namespace LinearTest.Time.Clock
open Parity
open scoped Classical

variable {p t k L b : ℕ} [Fact p.Prime] {I : Type}
    {q : Device p t k L b I} {i : ℕ} {G : Game.LCS}
    {e : Bits (scanTape p t k b i) ≃ Bits G.tape × Digits 2}

theorem PublicRows.valid (h : PublicRows (scanRow q i) G e) : ValidScanner q i :=
  ⟨h.coherent,h.distinct⟩

private theorem bus_transfer {Z : Type} [Fintype Z] {m : ℕ} {x y : List ℕ}
    {u v : Bus Z m} {P : Prop} (hx : x = encodeBus u) (hy : y = encodeBus v)
    (he : u = v ↔ P) : x = y ↔ P := by
  rw [hx,hy,encodeBus_eq]
  exact he

variable [Fintype I]

noncomputable def PublicRows.model (h : PublicRows (scanRow q i) G e) :
    Canon.Models (scanner q i h.valid) G where
  e := e
  row z y := bus_transfer (scanner_name q i h.valid z) (scanner_name q i h.valid y) (h.row z y)
  arity z := (congrArg (fun c : Bool => if c then 1 else 4)
    (scanner_single q i h.valid z)).trans (h.shape z).1
  rhs z := (scanner_rhs q i h.valid z).trans (h.shape z).2
  port z y u v := bus_transfer (scanner_label q i h.valid z u.val)
    (scanner_label q i h.valid y v.val) (h.port z y u v)

end LinearTest.Time.Clock

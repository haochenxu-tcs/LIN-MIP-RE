import Advance.LineScanner
import Advance.CanonBase

/-! # The canonical sampler output of the bit-tape scanner

Every variable name is the code of a whole column. The only extension to
ill-formed numeric inputs is reading the tape's low digits and reducing
a port number modulo four. -/
noncomputable section
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 600000
namespace LinearTest.Time.Clock
open Parity Names Encode
open scoped Classical

variable {p t k L b : ℕ} [Fact p.Prime] {I : Type} [Fintype I]
    (q : Device p t k L b I) (i : ℕ) (h : ValidScanner q i)

def scanner (h : ValidScanner q i) : Canon.Sampler where
  tape := scanTape p t k b i
  name r := encodeBus (scanRow q i (scanSeed _ r)).1
  label r a := encodeBus ((scanRow q i (scanSeed _ r)).2.2.2 (columnIndex a))
  single r := (scanRow q i (scanSeed _ r)).2.1
  rhs r := (scanRow q i (scanSeed _ r)).2.2.1
  coherent r s _ _ he := by
    have hy := h.coherent (scanSeed _ r) (scanSeed _ s) (encodeBus_injective he)
    rw [hy]
    exact ⟨rfl,rfl,fun _ _ => rfl⟩
  distinct r _ hs a b ha hb he := by
    have hy := h.distinct (scanSeed _ r) hs (encodeBus_injective he)
    exact (columnIndex_val ha).symm.trans ((congrArg Fin.val hy).trans (columnIndex_val hb))

variable (z : Bits (scanTape p t k b i))

theorem scanner_tape : (scanner q i h).tape = scanTape p t k b i := rfl

theorem scanner_name :
    (scanner q i h).name (Flat.bitsEquiv _ z).val = encodeBus (scanRow q i z).1 :=
  congrArg (fun x => encodeBus (scanRow q i x).1) (scanSeed_eq _ z)

theorem scanner_single :
    (scanner q i h).single (Flat.bitsEquiv _ z).val = (scanRow q i z).2.1 :=
  congrArg (fun x => (scanRow q i x).2.1) (scanSeed_eq _ z)

theorem scanner_rhs :
    (scanner q i h).rhs (Flat.bitsEquiv _ z).val = (scanRow q i z).2.2.1 :=
  congrArg (fun x => (scanRow q i x).2.2.1) (scanSeed_eq _ z)

theorem scanner_label (a : ℕ) :
    (scanner q i h).label (Flat.bitsEquiv _ z).val a =
      encodeBus ((scanRow q i z).2.2.2 (columnIndex a)) :=
  congrArg (fun x => encodeBus ((scanRow q i x).2.2.2 (columnIndex a))) (scanSeed_eq _ z)

theorem scanner_label_fin (a : Fin 4) :
    (scanner q i h).label (Flat.bitsEquiv _ z).val a.val =
      encodeBus ((scanRow q i z).2.2.2 a) := by
  rw [scanner_label,columnIndex_fin]

end LinearTest.Time.Clock

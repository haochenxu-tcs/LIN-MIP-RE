import Advance.ScannerSnapshot
import LinearTest.BinaryHardwire

/-! # From a scan device to one full finite row experiment

The tape retains all random bits. Coherence and distinctness are stated
before coding the bus symbols as naturals. -/
noncomputable section
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 450000
namespace LinearTest.Time.Clock
open Parity Names Encode
open scoped Classical

abbrev scanTape (p t k b : ℕ) [Fact p.Prime] (i : ℕ) :=
  count (i.log2 + 1) t k (slots p) b

variable {p t k L b : ℕ} [Fact p.Prime] {I : Type}
    (q : Device p t k L b I) (i : ℕ)

abbrev scanRow (z : Bits (scanTape p t k b i)) :=
  snapshot q (Structural.digits i) (Nat.succ_pos _) z

structure ValidScanner : Prop where
  coherent : ∀ z y, (scanRow q i z).1 = (scanRow q i y).1 → scanRow q i z = scanRow q i y
  distinct : ∀ z, (scanRow q i z).2.1 = false → Function.Injective (scanRow q i z).2.2.2

def columnIndex (a : ℕ) : Fin 4 := ⟨a%4,Nat.mod_lt a (by decide)⟩

theorem columnIndex_val {a : ℕ} (ha : a < 4) : (columnIndex a).val = a :=
  Nat.mod_eq_of_lt ha

@[simp] theorem columnIndex_fin (a : Fin 4) : columnIndex a.val = a :=
  Fin.ext (columnIndex_val a.isLt)

def scanSeed (r : ℕ) : Bits i := fun j => Flat.bits r j.val

@[simp] theorem scanSeed_eq (z : Bits i) : scanSeed i (Flat.bitsEquiv i z).val = z :=
  funext fun _ => Flat.bitsEquiv_apply _ _

open Primrec in
theorem scanTape_pr (p t k b : ℕ) [Fact p.Prime] : Primrec (scanTape p t k b) :=
  nat_add.comp (const (extra t k (slots p) b)) (nat_mul.comp
    (nat_add.comp Reduction.log2_pr (const 1)) (const 39))

open Primrec in
theorem columnIndex_pr : Primrec columnIndex :=
  fin_val_iff.mp (nat_mod.comp .id (const 4))

end LinearTest.Time.Clock

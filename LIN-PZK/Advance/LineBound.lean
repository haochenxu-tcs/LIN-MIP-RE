import Advance.LineSampler

/-! # Fixed finite alphabets, exact message lengths and the number of random bits -/
noncomputable section
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 450000
namespace LinearTest.Time.Clock
open Parity Names Encode
open scoped Classical

theorem encodeBus_lt {A : Type} [Fintype A] {m : ℕ} (u : Bus A m)
    {a : ℕ} (ha : a ∈ encodeBus u) : a < Fintype.card A := by
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
  exact symCode_lt _

variable {p t k L b : ℕ} [Fact p.Prime] {I : Type} [Fintype I]
    (q : Device p t k L b I) (i : ℕ) (h : ValidScanner q i)

def scanAlphabet (_q : Device p t k L b I) : ℕ :=
  max (Fintype.card (AKey (NameCol t k (slots p)) b))
    (Fintype.card (Option (VarSym (I ⊕ Cell) (NameCol t k (slots p)) p k L)))

def codedMessage (m W : ℕ) (x : List ℕ) := x.length = m ∧ ∀ a ∈ x, a < W

private theorem coded_bus {m W : ℕ} {A : Type} [Fintype A] (u : Bus A m)
    (h : Fintype.card A ≤ W) : codedMessage m W (encodeBus u) :=
  ⟨encodeBus_length _,fun _ ha => (encodeBus_lt _ ha).trans_le h⟩

theorem scanner_size :
    (scanner q i h).tape = extra t k (slots p) b + (i.log2 + 1)*39 ∧
    ∀ r, codedMessage (i.log2 + 1) (scanAlphabet q) ((scanner q i h).name r) ∧
      ∀ a, codedMessage (i.log2 + 1) (scanAlphabet q) ((scanner q i h).label r a) := by
  refine ⟨rfl,fun r => ⟨?_,fun a => ?_⟩⟩
  · exact coded_bus (scanRow q i (scanSeed _ r)).1 (le_max_left _ _)
  · exact coded_bus ((scanRow q i (scanSeed _ r)).2.2.2 (columnIndex a)) (le_max_right _ _)

end LinearTest.Time.Clock

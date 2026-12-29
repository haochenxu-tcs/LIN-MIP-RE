import Recovery.TimeHon
import Recovery.TimeTokens
import LinearTest.TableRE

/-! # The constant alphabet and constant structural source on the machine family

For the bit-table instances even the presentation's change of alphabet
disappears. The source on 0 + A.time bits and all anchor names below
are chosen before the machine code. The arithmetic test uses the same
gate polynomial H on every machine.
-/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace LinearTest.Time.Structural
open Table8 Parity
open scoped Classical

variable {k : ℕ} (H : PolyGate.Poly k) {U : Type} [Fintype U]
    (A : Hon.System 8 (arity H) (Tokens H) U)

def machines : Hon.Family 8 (arity H) Style (Tokens H) where
  plan := instancePlan H
  e _ := Equiv.refl _
  zero _ := rfl

def structuralTable (z : Bits (0 + A.time)) :=
  fixed A (align A (machines H) 0 z)

private theorem send_identity {I : Type} (v : Test I) : Hon.send id v = v := by
  cases v <;> simp [Hon.send,Test.rename,Function.comp_def]

omit [Fintype U] in
private theorem key_identity (i : ℕ) :
    (Hon.translate (r:=8) (H:=U) ((machines H).e i)).toFun = id := by
  funext a
  rcases a with _|m|j|v <;> rfl

theorem constant_source (ℓ i : ℕ) (z : Bits (0 + A.time)) :
    (A.presentation (machines H) ℓ).v i z =
      Draw.promote (i.log2 + 1) (structuralTable H A z) := by
  refine (congrFun (actual_source A (machines H) ℓ i) z).trans ?_
  unfold Probe.internal sender
  have he : (Hon.translate (r:=8) (H:=U) ((machines H).e i) :
      Hon.Native 8 (Tokens H) U → Hon.Native 8 (Tokens H) U) = id :=
    key_identity H i
  rw [he,send_identity]
  rfl

theorem constant_name (ℓ i : ℕ) (g : Draw.Gamma) :
    (A.presentation (machines H) ℓ).name i g = anchor (J:=Tokens H) (r:=8) (H:=U) g :=
  (actual_anchor A (machines H) ℓ i g).trans (congrFun (key_identity H i) _)

theorem constant_width (ℓ : ℕ) (z : Bits (0 + A.time)) :
    Test.Bounded (arity H) (2*A.span ℓ+3) (structuralTable H A z) :=
  fixed_width A (machines H) ℓ _

theorem convert_machine (p : ℕ) [Fact p.Prime] (ℓ i : ℕ) :
    let L := 2*A.span ℓ + 3
    let P := A.pad (machines H) i
    (Encode.conversion p (P.Native ⊕ Time.Cell) (arity H) L
      (WordGame.bits (Encode.cap p (arity H) L))).time
      (Encode.span p (Encode.fullWidth P)) =
      4 * (39 * (i.log2+1) + 2*A.time + arity H + 15 + Encode.slots p) := by
  have h := Encode.full_cost (A.pad (machines H) i) p (A.span ℓ)
  rw [padding A (machines H)] at h
  exact h

end LinearTest.Time.Structural

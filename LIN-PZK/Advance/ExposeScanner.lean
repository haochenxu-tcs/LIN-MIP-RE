import Advance.ExposeRows
import Advance.ExposeTape
import Advance.ExposeModel

/-! # One scanning program realizes the entire arithmetic parity family

The witness is chosen before the canonical input. Its outputs determine
the full equality relations on both players' questions, the sign and the
arity, on an explicit product tape. -/
noncomputable section
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 730000
namespace LinearTest.Time.Clock
open Table8 Parity Encode Structural
open scoped Classical

variable {a : ℕ} (H : PolyGate.Poly a) {U : Type} [Fintype U]
    (A : Hon.System 8 (arity H) (Tokens H) U) (p : ℕ) [Fact p.Prime]

theorem fields_public (i : ℕ) :
    PublicRows (fun z => rowSpec H A p i (takeFields H A p i z).1)
      ((presentation H A).verifier p i) (exposeTape H A p i) where
  coherent z y := rowSpec_coherent H A p i (takeFields H A p i z).1 (takeFields H A p i y).1
  distinct z := rowSpec_distinct H A p i (takeFields H A p i z).1
  row z y := rowSpec_exact H A p i (takeFields H A p i z).1 (takeFields H A p i y).1
  shape z := rowSpec_shape H A p i (takeFields H A p i z).1
  port z y := rowSpec_cross H A p i (takeFields H A p i z).1 (takeFields H A p i y).1

theorem delivers_public (q : Verifier H A p) (i : ℕ) (h : Delivers H A p q i) :
    PublicRows (scanRow q i) ((presentation H A).verifier p i) (exposeTape H A p i) :=
  (fields_public H A p i).congr h

theorem scanner_exact :
    ∃ q : Verifier H A p, ∀ i, Canonical i (number i) →
      ∃ h : ValidScanner q i,
        (∃ a : Canon.Models (scanner q i h) ((presentation H A).verifier p i),
          a.e = exposeTape H A p i) ∧
        Set.range (evaluate p q (Nat.succ_pos _) (digits i)) =
          Set.range (Game.score (G:=(presentation H A).verifier p i)) := by
  obtain ⟨q,hq⟩ := public_oracle H A p
  refine ⟨q,fun i hi => ?_⟩
  have h := delivers_public H A p q i (hq i hi).1
  exact ⟨h.valid,⟨h.model,rfl⟩,(hq i hi).2⟩

theorem scanner_models :
    ∃ q : Verifier H A p, ∀ i, Canonical i (number i) →
      ∃ h : ValidScanner q i,
        Nonempty (Canon.Models (scanner q i h) ((presentation H A).verifier p i)) := by
  obtain ⟨q,hq⟩ := scanner_exact H A p
  refine ⟨q,fun i hi => ?_⟩
  obtain ⟨h,⟨a,_⟩,_⟩ := hq i hi
  exact ⟨h,⟨a⟩⟩

end LinearTest.Time.Clock

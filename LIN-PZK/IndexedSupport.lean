import IndexedTape
import MixedTape

/-!
## Distinct tests emitted by the indexed sampler

The fixed-width pattern is the only extra input to the deterministic
compiler once one knows the names, shifts and decision predicate.
-/
noncomputable section
namespace PZK.IndexedTape.Plan
open LinearTest LinearTest.ChartsRecovery LinearTest.Chart LinearTest.Table8
  LinearTest.Parity LinearTest.Draw LinearTest.BitGame LinearTest.BitGame.ExternalPorts
  LinearTest.Test Finset
open scoped Classical

variable {K F : Type} {n : ℕ} (P : Plan K F n)

private def compileSignature (H : Type) (p : ℕ)
    (w : MixedTape.Signature P.bit.J Bool × Bits (n*101)) : Test (Letter K F H) :=
  let s := w.1
  if h : s.ar ≤ n*101 then
    let a : Access (Motion F) (Ground 8) (Key K) F :=
      via (k := s.ar)
        (fun i => (translate (s.off i),P.label (s.name i)))
        (fun z => decide (s.accept z)) (rename Sum.inl) (fun g => [(.inr g,true)])
    emit p (.query a.native.u a.native.accept (trim h w.2))
  else .raw []

private theorem compile_eq (H : Type) (p : ℕ) (z : P.Random) :
    P.compileSignature H p (MixedTape.signature P.bit z.1,z.2) = P.tests H p z := by
  simp only [compileSignature,MixedTape.signature,dif_pos (P.limited z.1).1]
  rfl

theorem fair_support {t : ℕ} (e : Bits t ≃ P.source.Ω) (H : Type) (p : ℕ) :
    (univ.image (P.fair e H p)).card ≤ MixedTape.support P.source * 2^(n*101) := by
  let signatures := univ.image (MixedTape.signature P.bit)
  let patterns := (univ : Finset (Bits (n*101)))
  have h : univ.image (P.fair e H p) ⊆
      (signatures ×ˢ patterns).image (P.compileSignature H p) := by
    intro x hx
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    let w := P.draw e z
    exact mem_image.mpr ⟨(MixedTape.signature P.bit w.1,w.2),
      mem_product.mpr ⟨mem_image_of_mem _ (mem_univ _),mem_univ _⟩, P.compile_eq H p w⟩
  refine (card_le_card h).trans (card_image_le.trans ?_)
  rw [card_product,show patterns.card = 2^(n*101) from card_univ.trans (bit_card _)]
  exact Nat.mul_le_mul_right _ (MixedTape.binary_support_le P.source)

end PZK.IndexedTape.Plan

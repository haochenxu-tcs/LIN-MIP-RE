import Advance.ClockExactRows

/-! # Reindex the scanner's whole random tape. No incidence bit is
discarded in the equivalence. The decoded row is independent of exactly
the two bits that the scanner overrides during the four lookups. -/
noncomputable section
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 780000
namespace LinearTest.Time.Clock
open Table8 Parity Encode Structural
open scoped Classical

variable {a : ℕ} (H : PolyGate.Poly a) {U : Type} [Fintype U]
    (A : Hon.System 8 (arity H) (Tokens H) U) (p : ℕ) [Fact p.Prime]

noncomputable abbrev SourceBits (i : ℕ) := Bits (size H A p (i.log2+1))

noncomputable def takeFields (i : ℕ) :
    SourceBits H A p i ≃ Structural.tape H A i p × Digits 2 :=
  (random (i.log2+1) (0+A.time) (arity H) (slots p) (bits H A p)).trans
    (deal p (i.log2+1) (0+A.time) (arity H) (bits H A p)).symm

noncomputable def exposeTape (i : ℕ) :
    SourceBits H A p i ≃ Bits ((presentation H A).verifier p i).tape × Digits 2 :=
  (takeFields H A p i).trans (Equiv.prodCongr (reindex _ _) (Equiv.refl _))

theorem exposeTape_fst (i : ℕ) (z : SourceBits H A p i) :
    (exposeTape H A p i z).1 = reindex _ _ (takeFields H A p i z).1 := rfl

theorem exposeTape_snd (i : ℕ) (z : SourceBits H A p i) :
    (exposeTape H A p i z).2 = (takeFields H A p i z).2 := rfl

noncomputable def Delivers (q : Verifier H A p) (i : ℕ) : Prop :=
  ∀ z : SourceBits H A p i, gather (Nat.succ_pos _) (query p q (digits i)
    (random (i.log2+1) (0+A.time) (arity H) (slots p) (bits H A p) z)) =
      rowSpec H A p i (takeFields H A p i z).1

theorem delivers_of_sampled (q : Verifier H A p) (i : ℕ)
    (h : ∀ x c, sampled H A p q i x c = rowSpec H A p i x) :
    Delivers H A p q i := by
  intro z
  let v := random (i.log2+1) (0+A.time) (arity H) (slots p) (bits H A p) z
  let D := deal p (i.log2+1) (0+A.time) (arity H) (bits H A p)
  have he := congrArg (fun y => gather (Nat.succ_pos _) (query p q (digits i) y))
    (D.apply_symm_apply v)
  exact he.symm.trans (h (takeFields H A p i z).1 (takeFields H A p i z).2)

theorem public_oracle :
    ∃ q : Verifier H A p, ∀ i, Canonical i (number i) →
      Delivers H A p q i ∧
      Set.range (evaluate p q (Nat.succ_pos _) (digits i)) =
        Set.range (Game.score (G:=(presentation H A).verifier p i)) := by
  obtain ⟨q,hq⟩ := row_oracle H A p
  exact ⟨q,fun i hi =>
    ⟨delivers_of_sampled H A p q i (hq i hi).1,(hq i hi).2⟩⟩

end LinearTest.Time.Clock

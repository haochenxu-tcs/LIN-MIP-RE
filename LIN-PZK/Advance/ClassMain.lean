import Advance.ClassReduction
import Advance.ClassPolynomial
import Advance.CanonNarrow
import Advance.UnitExtract

/-! Theorem 1.1. All parameters of the sampler, as well as the soundness
threshold, are chosen before the input, language or dimension. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 620000
set_option Elab.async false
namespace LinearTest.Language
attribute [local irreducible] Hon.System.time Hon.System.span
open Table8 Recovery Time Time.Clock Hon.Generate
open scoped Classical
variable {s : ℝ}

variable {W : Universal} {p : ℕ} [Fact p.Prime] {R : Lists W p}
    {C : OuterLists W p} {Z : Relations W p}

/-- Same s for the small class of linear-size column verifiers, for
arbitrary polynomial-time row oracles and for all effective descriptions. -/
theorem equalities (h : ReductionAt W p R C Z s) (hs : s < 1) :
    Recognizes Narrow s = RE ∧ LIN4 s = RE ∧ LIN s = RE ∧
    Recognizes (Described Canon.General.Effective) s = RE ∧
    Recognizes Canon.Renumbered s = RE := by
  have hN (G) (hG : Narrow G) : Polynomial G := Or.inr hG.2
  exact ⟨sandwich h hs (fun _ => id) (fun G hG => (hN G hG).accessible),
    sandwich h hs (fun G hG => ⟨hG.1,hN G hG⟩) (fun _ hG => hG.2.accessible),
    sandwich h hs hN (fun _ => Polynomial.accessible),
    sandwich h hs (fun G hG => (hN G hG).described) (fun _ => described_upper),
    sandwich h hs (fun G hG => (hN G hG).accessible) (fun _ => id)⟩

theorem theorem_1_1 :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧
      (∃ G : ℕ → Game.LCS, Narrow (G ∘ Reduction.payload) ∧ OnStrings G s ∧
        (∀ i, Game.ArityFour (G i)) ∧ (∀ i, halts i → Game.attained (G i)) ∧
        (∀ i, ¬ halts i → Game.value (G i) ≤ s) ∧ Compiles G s) ∧
      LIN4 s = RE ∧ LIN s = RE := by
  obtain ⟨s,h₀,h₁,p,hp,R,C,Z,h⟩ := parity_reduction
  have he := equalities h h₁
  exact ⟨s,h₀,h₁,⟨_,narrow_family _ p R C Z h.arity,strings h h₁,h.arity,h.perfect,
    h.sound,h.compile⟩,he.2.1,he.2.2.1⟩

theorem LIN_MIP_star_eq_RE : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ LIN s = RE := by
  obtain ⟨s,h₀,h₁,_,_,he⟩ := theorem_1_1
  exact ⟨s,h₀,h₁,he⟩

/-- Model-independent form, with a concrete lower inclusion and an
upper inclusion even for an unbounded computable clock. -/
theorem all_verifiers :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ RE ⊆ Recognizes Narrow s ∧
      Recognizes Canon.Renumbered s ⊆ RE ∧
      ∀ V : Family → Prop, (∀ G, Narrow G → V G) →
        (∀ G, V G → Canon.Renumbered G) → Recognizes V s = RE := by
  obtain ⟨s,h₀,h₁,_,_,_,_,_,h⟩ := parity_reduction
  exact ⟨s,h₀,h₁,scanned_lower h,upper h₁ (fun _ => id),fun _ => sandwich h h₁⟩

/-- One set of choices supports the physical transcripts, the integer
extraction, the arity-four reduction and the unrestricted equality. -/
theorem unified :
    let W := univPoly
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∃ (p : ℕ) (_ : Fact p.Prime)
      (R : Lists W p) (C : OuterLists W p) (Z : Relations W p) (η : ℝ),
      let G := family W p R C Z
      ReductionAt W p R C Z s ∧ CertifiedExtraction W p R C Z η ∧
      RawSystem W p (Dir W p) (Hon.install Z R) (required 8 p (Keys W) ∪ C) G ∧
      OnStrings G s ∧ Narrow (G ∘ Reduction.payload) ∧
      Recognizes Narrow s = RE ∧ LIN4 s = RE ∧ LIN s = RE ∧
      Recognizes (Described Canon.General.Effective) s = RE ∧
      Recognizes Canon.Renumbered s = RE := by
  intro W
  obtain ⟨s,h₀,h₁,p,hp,R,C,Z,η,h,hd⟩ := parity_integer_extraction
  letI : Fact p.Prime := hp
  exact ⟨s,h₀,h₁,p,hp,R,C,Z,η,h,hd,raw_family W p R C Z,strings h h₁,
    narrow_family W p R C Z h.arity,equalities h h₁⟩

end LinearTest.Language

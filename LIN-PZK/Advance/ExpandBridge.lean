import Advance.ExpandReady
import Advance.ExpandBits
import Advance.ExpandControls

/-! # The readout-to-core bridge for actual marks and controls -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000
namespace LinearTest.Hon.FiniteImage
open Filter ExpanderMass Expand Equiv Decomp ChartsRecovery Hamming Atom
open Generate Draw Test Words BitGame Parity
open scoped Classical Topology BigOperators
attribute [local irreducible] System.time

variable {r k p : ℕ} [Fact p.Prime] {J O : Type} [Fintype J]
    (σ : J → Shape r) (P : Relators r J (H r p J)) (C : Lift.Laws (directionMap r p J))
    (B : Family r k O J) (ℓ : ℕ) {l : Filter ℕ}
    {R : Plan.Presentation.MatrixData ((concrete k p σ P C).pad B) p}
    {S : ∀ i, ((concrete k p σ P C).pad B i).Points p} {d : ℕ → ℝ}
    (hs : ((concrete k p σ P C).presentation B ℓ).Readout R l S d)
    (hc : phiC r p J ⊆ C)
    {h : ℝ} {T : Tower (phiMark r p J) h (fun i => Pt (S i).dim) l}
    (hT : Accurate σ P C B S T) {f : ℕ → ℕ}

/-- Uniform error estimates in the common ambient space and agreement with the
literal permutations tested by the sampler on old component points. -/
def Realized (S : ∀ i, ((concrete k p σ P C).pad B i).Points p)
    {h : ℝ} (T : Tower (phiMark r p J) h (fun i => Pt (S i).dim) l)
    (f : ℕ → ℕ) (A : ∀ n, (T.S (f n)).Cell) : Prop :=
  ∃ (δ : ℕ → ℝ) (M : ∀ n, Marks J (Source r p J) (Cell T f A n)
      (onCell T f A n ∘ phiMark r p J) (δ n)) (q : ℕ) (D : Ready M h q),
    (∀ i, 0 ≤ δ i) ∧ Tendsto δ atTop (𝓝 0) ∧
    ∀ j, Tendsto (fun n => density {x : Cell T f A (n+q) |
      ¬∃ (hx : D.e n x ∈ D.Y n) (y : Cell T f A (n+q)),
        onBit σ P C B S (f (n+q)) j x.val = y.val ∧
          ((D.act n).act ((M (n+q)).z j) ⟨D.e n x,hx⟩).val = D.e n y}) atTop (𝓝 0)

include hs hc hT in
theorem bitReady (hh : 0 < h) (hf : Tendsto f atTop l) (A : ∀ n, (T.S (f n)).Cell) :
    Realized σ P C B S T f A := by
  obtain ⟨δ,M,hδ,ht,hv⟩ := bitMarks σ P C B ℓ hs hc hT hh hf A
  obtain ⟨q,⟨D⟩⟩ := ready M hh (fun n => (T.S (f n)).expands (A n)) ht
  refine ⟨δ,M,q,D,hδ,ht,fun j => ?_⟩
  have hlim := ((hv j).comp (tendsto_add_atTop_nat q)).add (D.marks (fun n => (M (n+q)).z j))
  rw [add_zero] at hlim
  refine squeeze_zero (fun _ => density_nonneg _) (fun n => ?_) hlim
  dsimp only [Function.comp_apply]
  apply density_union_bound
  intro x hx
  refine or_iff_not_imp_left.mpr ?_
  intro hy
  rintro ⟨hz,he⟩
  exact hx ⟨hz,_,not_not.mp hy,he⟩

include hs hc in
theorem readoutCores (hl : l ≤ atTop) {E : Type} [Countable E]
    (F : E → ∀ i, Pt (S i).dim → ℝ) (hn : ∀ j i x, 0 ≤ F j i x)
    (hf : ∀ j, Tendsto (fun i => 𝔼 x, F j i x) l (𝓝 0)) :
    ∃ h : ℝ, 0 < h ∧ ∃ T : Tower (phiMark r p J) h (fun i => Pt (S i).dim) l,
      Accurate σ P C B S T ∧ (∀ j, T.Tracks (F j)) ∧
      (∃ η : ℕ → ℝ, (∀ i, 0 < η i) ∧ Tendsto η l (𝓝 0) ∧
        ∀ᶠ i in l, η i ≤ 1/2 ∧ ∀ x, density ((T.S i).missed (onControls σ P C B S i x)
          (η i)) ≤ η i) ∧
      ∀ f : ℕ → ℕ, Tendsto f atTop l → ∀ A : ∀ n, (T.S (f n)).Cell,
        Realized σ P C B S T f A := by
  obtain ⟨h,hh,T,ht,hf'⟩ := fullExpand σ P C B ℓ hs hc hl F hn hf
  exact ⟨h,hh,T,ht,hf',phiMatching σ P C B ℓ hs hc ht.coverClose ht.rootClose hh hl,
    fun _ hg => bitReady σ P C B ℓ hs hc ht hh hg⟩

end LinearTest.Hon.FiniteImage

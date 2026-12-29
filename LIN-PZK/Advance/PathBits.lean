import Advance.PathCentral
import Advance.ExpandBridge

/-! # Readout bits, componentwise and on free cores, using one simultaneous
choice of finite groups for all control paths. -/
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
    {η : ℕ → ℝ} {G : Path.Atlas T} (hG : Path.Regulated G η)

theorem pathAtlas (hh : 0 < h) (hl : l ≤ atTop) :
    ∃ (G : Path.Atlas T) (η : ℕ → ℝ), Path.Regulated G η := by
  letI : Countable (PhiCover r p J) := phiCountable r p J
  exact Path.regulated T (phiT r p J) (phiMark_generates r p J) hh hl

abbrev pathMarks (A : ∀ n, (T.S (f n)).Cell) (n : ℕ) :
    Marks J (Source r p J) (Cell T f A n) (onCell T f A n ∘ phiMark r p J) (η (f n)) :=
  G.marks hG (onBit σ P C B S) (f n) (A n)

include hs hc hT in
theorem pathBitMarks (hf : Tendsto f atTop l) (A : ∀ n, (T.S (f n)).Cell) :
    ∀ j, Tendsto (fun n => density {x : Cell T f A n |
      onBit σ P C B S (f n) j x.val ≠ ((pathMarks σ P C B hG A n).V
        ((pathMarks σ P C B hG A n).z j) x).val}) atTop (𝓝 0) := by
  apply G.recovered hG (onBit σ P C B S) hf A (hT.retains σ P C B)
    (phiPerm_mul σ P C B ℓ hs hc) (phiMark_generates r p J) (bitLift r p)
    (bitClose σ P C B ℓ hs hc) _ (bit_mul σ P C B ℓ hs)
  · intro j z
    have hz : Close l (fun i => phiPerm σ P C B S i (phiMark r p J z))
        (fun i => onRoots σ P C B S i z) := phiPerm_gen σ P C B ℓ hs hc z
    exact Centralizes.change (W := fun i => onRoots σ P C B S i z)
      (bit_comm σ P C B ℓ hs j z) hz.symm
  · intro j
    exact hT.eqn (.inl (bitLift r p j)) (.inr (.inr (.inr j))) (bitClose σ P C B ℓ hs hc j)

include hs hc hT in
theorem pathBitReady (hh : 0 < h) (hf : Tendsto f atTop l) (A : ∀ n, (T.S (f n)).Cell) :
    ∃ (q : ℕ) (D : Ready (pathMarks σ P C B hG A) h q),
      ∀ j, Tendsto (fun n => density {x : Cell T f A (n+q) |
        ¬∃ (hx : D.e n x ∈ D.Y n) (y : Cell T f A (n+q)),
          onBit σ P C B S (f (n+q)) j x.val = y.val ∧
            ((D.act n).act ((pathMarks σ P C B hG A (n+q)).z j) ⟨D.e n x,hx⟩).val =
              D.e n y}) atTop (𝓝 0) := by
  let M := pathMarks σ P C B hG A
  have hv := pathBitMarks σ P C B ℓ hs hc hT hG hf A
  obtain ⟨q,⟨D⟩⟩ := ready M hh (fun n => (T.S (f n)).expands (A n)) (hG.tends.comp hf)
  refine ⟨q,D,fun j => ?_⟩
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

end LinearTest.Hon.FiniteImage

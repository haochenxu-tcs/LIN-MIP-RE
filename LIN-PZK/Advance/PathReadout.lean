import Advance.PathTransfer
import Advance.PathBits
import Advance.PathBuild

/-! # The actual tower, with every fixed bit-conjugation rule tracked
on the very same atlas. No extra local checks on the readout are required. -/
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

include hs hc hT in
theorem pathRepresents {G : Path.Atlas T} {η : ℕ → ℝ} (hG : Path.Regulated G η) :
    Path.Represents G (onBit σ P C B S) :=
  fun _ hf => pathBitMarks σ P C B ℓ hs hc hT hG hf

include hs hc in
theorem readoutNetwork (hl : l ≤ atTop) {E : Type} [Countable E]
    (F : E → ∀ i, Pt (S i).dim → ℝ) (hn : ∀ j i x, 0 ≤ F j i x)
    (hf : ∀ j, Tendsto (fun i => 𝔼 x, F j i x) l (𝓝 0)) :
    ∃ h : ℝ, 0 < h ∧ ∃ (T : Tower (phiMark r p J) h (fun i => Pt (S i).dim) l)
      (δ η : ℕ → ℝ) (N : Path.Network T (onControls σ P C B S) δ),
      Accurate σ P C B S T ∧ (∀ j, T.Tracks (F j)) ∧ Path.Regulated N.G η ∧
      Path.Remembers T (onControls σ P C B S) (onBit σ P C B S) ∧
      Path.Represents N.G (onBit σ P C B S) := by
  let U := onControls σ P C B S
  let u := onBit σ P C B S
  let K := {z : W (Controls r) × J × J // Path.Rule (X:=fun i => Pt (S i).dim)
    l U u z.1 z.2.1 z.2.2}
  let p₁ := fun (z : K) i => Path.execute U z.val.1 i * u i z.val.2.1
  let p₂ := fun (z : K) i => u i z.val.2.2 * Path.execute U z.val.1 i
  let W' : E ⊕ K → ∀ i, Pt (S i).dim → ℝ := Sum.elim F
    (fun z i => mismatch (p₁ z i) (p₂ z i))
  have hwn : ∀ z i x, 0 ≤ W' z i x := by
    rintro (z|z) i x
    · exact hn z i x
    · exact mismatch_nn _ _ _
  have hwf : ∀ z, Tendsto (fun i => 𝔼 x, W' z i x) l (𝓝 0) := by
    rintro (z|z)
    · exact hf z
    · apply Tendsto.congr' _ (show Tendsto (fun i => Hamming.d (p₁ z i) (p₂ z i)) l (𝓝 0) from z.property)
      exact Eventually.of_forall fun i => (mismatch_distance (p₁ z i) (p₂ z i)).symm
  obtain ⟨h,hh,T,δ,η,N,ht,hw,hG⟩ := readoutPaths σ P C B ℓ hs hc hl W' hwn hwf
  exact ⟨h,hh,T,δ,η,N,ht,fun j => hw (.inl j),hG,
    fun w j k he => hw (.inr ⟨(w,j,k),he⟩),pathRepresents σ P C B ℓ hs hc ht hG⟩

end LinearTest.Hon.FiniteImage

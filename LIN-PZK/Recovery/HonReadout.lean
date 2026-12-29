import Recovery.HonEquations
import LinearTest.DrawLimits

/-! # Consequences for the actual points of the sampler

The commutator test is oriented with the anchor first. Its uniform
extension consequently applies at all external labels. The extra
singleton masks turn the phase invariances into Hamming estimates
on the same points.
-/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
namespace LinearTest.Hon
open Draw Test Words BitGame BitGame.ExternalPorts ChartsRecovery Parity Filter Atom
open scoped Classical Topology Matrix

variable {r k p : ℕ} {O J H : Type} [Fintype J] [Fintype H]

namespace System
variable (A : System r k J H) (B : Family r k O J) (ℓ : ℕ) [Fact p.Prime]
    {l : Filter ℕ} {R : Plan.Presentation.MatrixData (A.pad B) p}
    {S : ∀ i, (A.pad B i).Points p} {d : ℕ → ℝ}
    (hs : (A.presentation B ℓ).Readout R l S d)

def HasColor : Prop := ∀ a : Controls r, A.Has (colorGuard (single (control a)))

include hs

theorem external_uniform (h : A.ExternalSplit) (g : Ground r) :
    ∃ b : ℕ → ℝ, Tendsto b l (𝓝 0) ∧ ∀ i s,
      disagreement ((S i).external s * (S i).native (some (.inl g)))
        ((S i).native (some (.inl g)) * (S i).external s) ≤ b i :=
  hs.comm (fun _ => some (.inl g)) (fun i => A.every B ℓ i _)
    (A.external_chart B ℓ h g)

theorem invariant (h : A.HasColor) (h₂ : (2 : ZMod p) ≠ 0) (a : Controls r) :
    Tendsto (fun i => colorLoss (S i).native (S i).f
      (single (translate (B.e i) (control a)))) l (𝓝 0) := by
  apply (A.roster B).guard_limit (A.check B ℓ) hs h₂
  intro i
  obtain ⟨x,hx⟩ := h a
  refine ⟨.inr (.inr x),?_⟩
  change send (translate (B.e i)) (A.extra x) = _
  rw [hx]
  rfl

theorem word_limit {w : W (Native r J H)} (hw : A.Has (.raw w)) :
    Tendsto (fun i => Hamming.d
      (word (orient (fun j => (S i).native (translate (B.e i) j))) w) 1) l (𝓝 0) := by
  have hl := (A.roster B).raw_limit (A.check B ℓ) hs
    (fun i => rename (translate (B.e i)) w) (by
      intro i
      obtain ⟨x,hx⟩ := hw
      refine ⟨.inr (.inr x),?_⟩
      change send (translate (B.e i)) (A.extra x) = _
      rw [hx]
      rfl) (fun _ => rfl)
  simpa only [rename_eval] using hl

end System

theorem basic_color (k p : ℕ) (σ : J → Shape r) (H : Type) [Fintype H] [Add H] (hk : 1 ≤ k) :
    (basic k p σ H).HasColor := by
  intro a
  refine ⟨.inl (.inl (.inr (.inr a))),?_⟩
  exact if_pos hk

namespace Generate
variable [Fact p.Prime] (σ : J → Shape r) (R : Relators r J (Generate.H r p J))
    (C : Lift.Laws (directionMap r p J))

theorem concrete_split : (concrete k p σ R C).ExternalSplit := by
  intro g a
  obtain ⟨x,hx⟩ := basic_split k p σ (Generate.H r p J) g a
  exact ⟨.inl (.inl (.inl x)),hx⟩

theorem concrete_color (hk : 1 ≤ k) : (concrete k p σ R C).HasColor := by
  intro a
  obtain ⟨x,hx⟩ := basic_color k p σ (Generate.H r p J) hk a
  exact ⟨.inl (.inl (.inl x)),hx⟩

theorem concrete_word (x : EntryName r p J) :
    (concrete k p σ R C).Has (.raw (rename Lift.spell (check x))) :=
  ⟨.inr ⟨⟨check x,check_eq x⟩,Finset.mem_union_left _ (includes x)⟩,rfl⟩

end Generate
end LinearTest.Hon

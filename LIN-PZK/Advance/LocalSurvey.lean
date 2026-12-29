import Advance.LocalResult
/-! The local code conclusion for one ordinary sequence. The component
sequence may be chosen after the tower, even if its relative weights vanish.
The same tower admits partial matchings for every tested control. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 360000
namespace LinearTest.Hon.FiniteImage
open Filter ExpanderMass Expand Equiv Decomp ChartsRecovery Atom
open Generate Draw Test Words BitGame Parity
open scoped Classical Topology BigOperators
attribute [local irreducible] System.time System.span

variable {r k p : ℕ} [Fact p.Prime] {J O : Type} [Fintype J]
    (σ : J → Shape r) (P : Relators r J (H r p J)) (C : Lift.Laws (directionMap r p J))
    (B : Family r k O J) (ℓ : ℕ) {l : Filter ℕ}
    {R : Plan.Presentation.MatrixData ((concrete k p σ P C).pad B) p}
    {S : ∀ i, ((concrete k p σ P C).pad B i).Points p} {d : ℕ → ℝ}
    (hs : ((concrete k p σ P C).presentation B ℓ).Readout R l S d)
    (hc : phiC r p J ⊆ C)
    {h : ℝ} {T : Tower (phiMark r p J) h (fun i => Pt (S i).dim) l}
    (hT : Accurate σ P C B S T) {f : ℕ → ℕ}
    {δ η : ℝ} (hp : Repair.Flags.Sufficient (exponent r J) p δ η)


def Survey (S : ∀ i, ((concrete k p σ P C).pad B i).Points p)
    (T : Tower (phiMark r p J) h (fun i => Pt (S i).dim) atTop) (η : ℝ) : Prop :=
  0 < h ∧ Accurate σ P C B S T ∧ ColorTests σ P C B S T ∧
  (∃ ρ : ℕ → ℝ, (∀ i, 0 < ρ i) ∧ Tendsto ρ atTop (𝓝 0) ∧
    ∀ᶠ i in atTop, ρ i ≤ 1/2 ∧ ∀ x,
      density ((T.S i).missed (onControls σ P C B S i x) (ρ i)) ≤ ρ i) ∧
  (∀ f : ℕ → ℕ, Tendsto f atTop atTop → ∀ A : ∀ n, (T.S (f n)).Cell,
    ComponentCode σ P C B S T f A η) ∧
  (∃ m : ℕ, ∃ A : ∀ n, (T.S (n+m)).Cell,
    HasSignal σ P C B S (T:=T) (f:=fun n => n+m) A)

theorem survey (hs : ((concrete k p σ P C).presentation B ℓ).Readout R atTop S d)
    (hc : phiC r p J ⊆ C) (hp : Repair.Flags.Sufficient (exponent r J) p δ η)
    {E : Type} [Countable E] (F : E → ∀ i, Pt (S i).dim → ℝ)
    (hn : ∀ j i x, 0 ≤ F j i x) (hf : ∀ j, Tendsto (fun i => 𝔼 x, F j i x) atTop (𝓝 0)) :
    ∃ h : ℝ, ∃ T : Tower (phiMark r p J) h (fun i => Pt (S i).dim) atTop,
      Survey σ P C B S T η ∧ ∀ j, T.Tracks (F j) := by
  obtain ⟨a,ha,D,hD,hcol,ht⟩ := colorExpand σ P C B ℓ hs hc le_rfl F hn hf
  have hh := phiMatching σ P C B ℓ hs hc hD.coverClose hD.rootClose ha le_rfl
  refine ⟨a,D,⟨ha,hD,hcol,hh,fun _ h' => component_code σ P C B ℓ hs hc hD hp ha hcol h',?_⟩,ht⟩
  haveI : ∀ i, Nonempty (Pt (S i).dim) := fun i => by
    apply Fintype.card_pos_iff.mp
    have h' := hs.positive i
    unfold N at h'
    exact_mod_cast h'
  have H := (D.cover.eventually_lt_const (by norm_num : (0:ℝ) < 1/144)).and
    (hs.signal (1/48) (by norm_num))
  obtain ⟨m,hm⟩ := eventually_atTop.mp H
  have hi := fun n => hm (n+m) (Nat.le_add_left _ _)
  choose A hA using fun n => signal_cell (D.S (n+m))
    (liftColor (S (n+m)).dim (S (n+m)).f) (hi n).1 (hi n).2
  exact ⟨m,A,Eventually.of_forall hA⟩

end LinearTest.Hon.FiniteImage

import Advance.PacketRules
import Advance.PacketSelection
/-! One ordinary subsequence, with the same network used for every
control path, for the colors, and for the bit shifts on every rank. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 550000
namespace LinearTest.Hon.FiniteImage
open Filter ExpanderMass Expand Equiv Decomp ChartsRecovery Atom
open Generate Draw Test Words BitGame Parity Finset
open scoped Classical Topology BigOperators
attribute [local irreducible] System.time System.span
variable {r k p : ℕ} [Fact p.Prime] {J O : Type} [Fintype J]
    (σ : J → Shape r) (P : Relators r J (H r p J)) (C : Lift.Laws (directionMap r p J))
    (B : Family r k O J)
    (S : ∀ i, ((concrete k p σ P C).pad B i).Points p) (η : ℝ)

structure Scheme where
  h : ℝ
  T : Tower (phiMark r p J) h (fun i => Pt (S i).dim) atTop
  ρ : ℕ → ℝ
  ε : ℕ → ℝ
  N : Path.Network T (onControls σ P C B S) ρ
  reg : Path.Regulated N.G ε
  rules : Path.Remembers T (onControls σ P C B S) (onBit σ P C B S)
  represents : Path.Represents N.G (onBit σ P C B S)
  surv : Survey σ P C B S T η
  φ : ℕ → ℕ
  strict : StrictMono φ
  D : ∀ n, Collection σ P C B S T η (φ n) (rate n)
  aligned : ∀ n, Attached σ P C B S T reg (D n)

def Deployed : Prop :=
  ∀ {E : Type} [Countable E] (F : E → ∀ i, Pt (S i).dim → ℝ),
    (∀ j i x, 0 ≤ F j i x) → (∀ j, Tendsto (fun i => 𝔼 x, F j i x) atTop (𝓝 0)) →
    ∃ M : Scheme σ P C B S η, ∀ j, M.T.Tracks (F j)

theorem deploy {ℓ : ℕ}
    {R : Plan.Presentation.MatrixData ((concrete k p σ P C).pad B) p} {d : ℕ → ℝ}
    (hs : ((concrete k p σ P C).presentation B ℓ).Readout R atTop S d)
    (hc : phiC r p J ⊆ C) {δ : ℝ}
    (hp : Repair.Flags.Sufficient (exponent r J) p δ η) :
    Deployed σ P C B S η := by
  intro E inst F hn hf
  obtain ⟨a,T,ρ,ε,N,hG,hr,hz,hT,ht⟩ := rules_survey σ P C B ℓ hs hc hp F hn hf
  obtain ⟨φ,hφ,D,hD⟩ := choose_collection σ P C B S T hG hs hc hp hT
  exact ⟨⟨a,T,ρ,ε,N,hG,hr,hz,hT,φ,hφ,D,hD⟩,ht⟩

namespace Scheme
variable {σ P C B S η} (M : Scheme σ P C B S η)

abbrev Wiring := ∀ n, (M.D n).Wiring

theorem wired : Nonempty M.Wiring :=
  ⟨fun n => (M.D n).initial.some⟩

abbrev geo (W : M.Wiring) (n : ℕ) := (M.D n).geometry (W n)

include M in
theorem dist_pos : 0 < min (distance r p J η) 1 :=
  lt_min (survey_distance σ P C B S M.T M.surv) zero_lt_one

theorem valid (W : M.Wiring) (n : ℕ) :
    (M.geo W n).Valid (min (distance r p J η) 1) 2304 := by
  have h := (M.D n).valid (W n)
  exact { h with rel := fun j x =>
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)).trans (h.rel j x) }

theorem repair_limit (W : M.Wiring) :
    Tendsto (fun n => (M.geo W n).repairError) atTop (𝓝 0) :=
  squeeze_zero (fun n => (M.D n).repair_nn (W n))
    (fun n => (M.D n).repair_le (W n)) rate_limit

end Scheme
end LinearTest.Hon.FiniteImage

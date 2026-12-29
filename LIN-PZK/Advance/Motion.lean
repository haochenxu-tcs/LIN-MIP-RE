import Advance.LocalSurvey
import Advance.SequentialGap
import Advance.OuterJoint
import Advance.RankFinal
/-! Uniform soundness reduced to the two remaining mathematical obligations.
The residual transport problem uses ordinary point sequences. It quantifies
over no matrix, verifier, strategy, ultrafilter, or halting predicate. -/
noncomputable section
namespace LinearTest.Recovery
open Draw Draw.Plan Draw.Plan.Presentation Filter Finset Framing ChartsRecovery
open Test Words BitGame BitGame.ExternalPorts Parity Atom
open scoped Classical Topology Matrix BigOperators
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 410000
attribute [local irreducible] Hon.System.time Hon.System.span

variable {r k L p : ℕ} {O : Type} {P : ℕ → Plan r k O} (D : Presentation P L)

open Hon Hon.Generate Hon.FiniteImage
open Table8
section General
variable [Fact p.Prime] {J : Type} [Fintype J]
    (σ : J → Shape r) (P₀ : Relators r J (H r p J)) (C₀ : Lift.Laws (directionMap r p J))
    (B : Hon.Family r k O J) (ℓ : ℕ) (V : O → Shape r) (η : ℝ)

/-- All local conclusions are required on the very same point set.
A geometric proof may prescribe additional countably many tests. -/
def Prepared (S : ∀ i, ((concrete k p σ P₀ C₀).pad B i).Points p) : Prop :=
  ∀ {E : Type} [Countable E] (F : E → ∀ i, Pt (S i).dim → ℝ),
    (∀ j i x, 0 ≤ F j i x) → (∀ j, Tendsto (fun i => 𝔼 x, F j i x) atTop (𝓝 0)) →
    ∃ h : ℝ, ∃ T : Expand.Tower (phiMark r p J) h (fun i => Pt (S i).dim) atTop,
      Survey σ P₀ C₀ B S T η ∧ ∀ j, T.Tracks (F j)

def Motion : Prop :=
  let A := concrete k p σ P₀ C₀
  ∀ (e : ℕ → ℕ) (S : ∀ n, (A.pad B (e n)).Points p) (d : ℕ → ℝ),
    PointData (A.presentation (B.along e) ℓ) p S d →
    Prepared σ P₀ C₀ (B.along e) η S →
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      BudgetAt (A.pad B ∘ (e ∘ ψ)) V (fun n => S (ψ n)) atTop

theorem preparation {δ : ℝ} (hp : Repair.Flags.Sufficient (exponent r J) p δ η)
    (hc : phiC r p J ⊆ C₀)
    {R : MatrixData ((concrete k p σ P₀ C₀).pad B) p}
    {S : ∀ i, ((concrete k p σ P₀ C₀).pad B i).Points p} {d : ℕ → ℝ}
    (hs : ((concrete k p σ P₀ C₀).presentation B ℓ).Readout R atTop S d) :
    Prepared σ P₀ C₀ B η S :=
  fun F hn hf => survey σ P₀ C₀ B ℓ hs hc hp F hn hf

theorem motion_excludes {δ : ℝ} (hp : Repair.Flags.Sufficient (exponent r J) p δ η)
    (hc : phiC r p J ⊆ C₀) (hm : Motion σ P₀ C₀ B ℓ V η) :
    ¬ BadSequence ((concrete k p σ P₀ C₀).presentation B ℓ) V p := by
  rintro ⟨e,R,S,d,_,hs,_,hb⟩
  let A := concrete k p σ P₀ C₀
  have hS := A.reindex B ℓ e hs
  have ha := roster_anchor A (B.along e) ℓ (concrete_split σ P₀ C₀)
  obtain ⟨ψ,hψ,ht⟩ := hm e S d (points_of_readout _ ha hS)
    (preparation σ P₀ C₀ (B.along e) ℓ η hp hc hS)
  exact (hb ψ hψ).2 ht

end General

variable (W : Universal) (p : ℕ) [Fact p.Prime]
    (R : Lists W p) (C : OuterLists W p) (Z : Relations W p)

def StageMotion (η : ℝ) : Prop :=
  Motion (shapes W) (Hon.install Z R) C (book W) scale layout η

theorem motion_gap {δ η : ℝ} (hp : Repair.Flags.Sufficient (exponent 8 (Keys W)) p δ η)
    (hc : phiC 8 p (Keys W) ⊆ C) (h2 : (2 : ZMod p) ≠ 0)
    (hz : RelativeT.Property (Internal.Presented (Hon.equations Z)) ⊤)
    (ha : Algebras W p R C Z) (hm : StageMotion W p R C Z η) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧
      (∀ i, ¬ halts i → Game.value (family W p R C Z i) ≤ s) ∧
      Compiles (family W p R C Z) s ∧
      ∀ i, (∃ z, Certificate W i z) ↔ s < Game.value (family W p R C Z i) := by
  have h := ordinary_alternative W p R C Z h2 hz
  have hbad : ¬ BadSequence (checks W p R C Z) layout p :=
    motion_excludes (shapes W) (Hon.install Z R) C (book W) scale layout η hp hc hm
  obtain ⟨s,h0,h1,hn⟩ := h.resolve_right (not_or_intro (not_not.mpr ha) hbad)
  have hyes := fun i => (complete W p R C Z h2 i).2
  refine ⟨s,h0,h1,hn,preprocess _ _ (fun i => (complete W p R C Z h2 i).1) hyes hn,?_⟩
  intro i
  rw [← witness_iff]
  constructor
  · intro hi
    exact h1.trans_eq (Game.attained_value (hyes i hi)).symm
  · intro hi
    exact by_contra fun hno => (not_lt.mpr (hn i hno)) hi

end LinearTest.Recovery

import Advance.QuotTests
import Recovery.MassEdits

/-! Every generator of the expanding graph is read by a singleton
panel word. The same word induces exactly its prescribed left translation
on the auxiliary finite quotient. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
namespace LinearTest.Hon.FiniteImage
open Draw Test Words BitGame ChartsRecovery Parity Filter Atom Panel Generate Equiv
open Expand Decomp ExpanderMass Finset
open scoped Classical Topology BigOperators
attribute [local irreducible] System.time

variable {r k p : ℕ} [Fact p.Prime] {J O : Type} [Fintype J]

def genSlot : Source r p J → (fixed r p J).Letter
  | (0,x) => ⟨(0,true),(coeffMap r p J).rangeRestrict x⟩
  | (1,x) => ⟨(2,true),x none⟩
  | (2,x) => ⟨(2,false),x none⟩

theorem genSlot_spec (z : Source r p J) :
    (kind (genSlot z).1, label r p J (genSlot z).1 (genSlot z).2) =
    (z.1,normalized z.1 (z.2,z.2 none)) := by
  rcases z with ⟨a,x⟩
  fin_cases a <;> rfl

theorem genSlot_actual (z : Source r p J) :
    let t := genSlot z
    actual r p J t.1.1 ((fixed r p J).translation t.1 t.2) = phiGen r p J z := by
  intro t
  rw [translation_root]
  have e := congrArg (fun y : RootLabel r p J =>
    root (next_ne y.1) (baseCoeff y.1 y.2)) (genSlot_spec z)
  refine e.trans ?_
  change root (next_ne z.1) (baseCoeff z.1 (normalized z.1 (z.2,z.2 none))) = _
  rw [← normalized_eq]
  rfl

def shift (z : Source r p J) : Perm (Q r p J) :=
  Equiv.mulLeft (proj r p J (phiGen r p J z))

theorem genSlot_shift (z : Source r p J) :
    let t := genSlot z
    ((fixed r p J).quotient t.1.1).perm ((fixed r p J).translation t.1 t.2) = shift z := by
  intro t
  apply Equiv.ext
  intro q
  exact congrArg (fun y => proj r p J y * q) (genSlot_actual z)

theorem density_pull {X Q : Type} [Fintype X] [Fintype Q] [Nonempty Q]
    (s : Set X) : density {z : X × Q | z.1 ∈ s} = density s := by
  rw [← Pruning.Corners.ChamberSlots.avg_ind,← Pruning.Corners.ChamberSlots.avg_ind,
    ← univ_product_univ,expect_product]
  refine expect_congr rfl fun x _ => ?_
  change (𝔼 _ : Q, Repair.ind (x ∈ s)) = Repair.ind (x ∈ s)
  exact Fintype.expect_const _

theorem diagonal_close {X : ℕ → Type} [∀ n, Fintype (X n)]
    {Q : Type} [Fintype Q] [Nonempty Q] {l : Filter ℕ}
    {s t : ∀ n, Perm (X n)} (hs : Panel.Close l s t) (u : Perm Q) :
    Panel.Close l (fun n => prodCongr (s n) u) (fun n => prodCongr (t n) u) := by
  apply Tendsto.congr' _ hs
  filter_upwards with n
  refine (density_pull (Q:=Q) {x | s n x ≠ t n x}).symm.trans ?_
  apply congrArg density
  ext x
  simp [Prod.map]

variable (σ : J → Shape r) (P : Relators r J (H r p J)) (C : Lift.Laws (directionMap r p J))
    (B : Family r k O J) (ℓ : ℕ) {l : Filter ℕ}
    {R : Plan.Presentation.MatrixData ((concrete k p σ P C).pad B) p}
    {S : ∀ i, ((concrete k p σ P C).pad B i).Points p} {d : ℕ → ℝ}
    (hs : ((concrete k p σ P C).presentation B ℓ).Readout R l S d)

include hs in
theorem genSlot_close (z : Source r p J) :
    let t := genSlot z
    Panel.Close l (fun n => run (concrete k p σ P C) B S t.1.1 n
      ((fixed r p J).translation t.1 t.2)) (fun i => onRoots σ P C B S i z) := by
  intro t
  have hz := full_zero B ℓ (directionMap r p J) σ P (required r p J ∪ C) hs
  refine (raw_near _ B S hz t.1 t.2).trans ?_
  have e := congrArg (fun y : RootLabel r p J =>
    rootSeq (concrete k p σ P C) B S y.1 y.2) (genSlot_spec z)
  change rootSeq (concrete k p σ P C) B S (kind t.1) (label r p J t.1 t.2) =
    rootSeq (concrete k p σ P C) B S z.1 (normalized z.1 (z.2,z.2 none)) at e
  rw [e]
  exact (normalized_limit σ P C B ℓ hs z.1 (z.2,z.2 none)).symm

end LinearTest.Hon.FiniteImage

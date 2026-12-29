import Recovery.GeoSizes
import Recovery.GeoAction

/-! # Input data on the original, unpruned flags of P 4.2

A flag specifies a corner and a choice of which of its two panels to
cross first. Triangle closure on non-erased corners is the braid relation
for crossing and changing that choice. A panel has one affine torsor
coordinate in both directions. No spaces of retained flags, connected
components, codes or selected words are part of these inputs. -/
noncomputable section
namespace LinearTest.Repair.Source
open Finset Star Flags Pruning
open scoped Classical
variable {p m : ℕ} [Fact p.Prime] (A : Source p)

structure Assembly (m : ℕ) where
  labels : A.Labels m
  erase : ∀ i, A.H.erased (A.H.flip i) ↔ A.H.erased i
  circuit : ∀ i, ¬ A.H.erased i →
    A.H.flip (A.H.swap (A.H.flip i)) = A.H.swap (A.H.flip (A.H.swap i))
  frame : A.E → Frame p A.F
  reverse : ∀ i, frame (A.H.edge (A.H.swap i)) = frame (A.H.edge i)
  match_coord : ∀ i, (frame (A.H.edge i)).coord (A.H.swap i) = (frame (A.H.edge i)).coord i
  along_rows : ∀ v i, A.H.base i = v → A.sign i = 1 →
    ∃ (e : (frame (A.H.edge i)).D ≃ₗ[ZMod p] A.U v) (b : A.U v),
      ∀ j, A.H.edge j = A.H.edge i → (A.loc v j).1 = e ((frame (A.H.edge i)).coord j) + b
  along_lines : ∀ v i, A.H.base i = v → A.sign i ≠ 1 →
    ∃ (e : (frame (A.H.edge i)).D ≃ₗ[ZMod p] ZMod p) (b : ZMod p),
      ∀ j, A.H.edge j = A.H.edge i → (A.loc v j).2.1 = e ((frame (A.H.edge i)).coord j) + b

variable (L : Type) [Group L] [MulAction L A.F] [MulAction L A.V] [MulAction L A.E]

/-- The original action preserves the crossing and flip permutations.
In local charts it intertwines row and line translations. -/
structure Transports : Prop where
  action : A.H.Action L
  chart : ∀ (a : L) v, ∃ (τ : W (A.U v) p → W (A.U (a • v)) p)
      (α : A.U v → A.U (a • v)) (β : ZMod p → ZMod p),
    (∀ d w, τ (row d w) = row (α d) (τ w)) ∧
    (∀ b w, τ (line b w) = line (β b) (τ w)) ∧
    ∀ j, A.H.base j = v → A.loc (a • v) (a • j) = τ (A.loc v j)

namespace Assembly
variable {A L} (G : A.Assembly m) (h : A.Transports L)
    {B : Set A.V} {R : Set A.E} (hs : A.H.Symm R)

include G hs in
theorem flip_survives (i : A.F) (hi : ¬ A.H.lost B R i) : ¬ A.H.lost B R (A.H.flip i) := by
  have he : ¬ A.H.erased i := fun e => hi (.inl e)
  have hm (j : A.F) : A.H.missing B R (A.H.swap j) ↔ A.H.missing B R j := by
    unfold Corners.missing
    rw [hs j,Corners.head_swap,show A.H.base (A.H.swap j) = A.H.head j from rfl]
    tauto
  unfold Corners.lost at *
  rw [G.erase,A.H.flip_sq i,G.circuit i he,hm]
  tauto

/-- The surviving flags inherit the two involutions. -/
def deck (B : Set A.V) {R : Set A.E} (hs : A.H.Symm R) : Deck A.F A.V where
  atV := A.H.base
  rev := A.H.swap
  tip := A.H.flip
  live i := ¬ A.H.lost B R i
  rev_sq := A.H.swap_sq
  tip_sq := A.H.flip_sq
  vert_tip := A.H.base_flip
  tip_ne := A.flip_ne
  distinct i := by simpa only [one_smul] using h.action.types 1 i
  braid i hi := G.circuit i (fun e => hi (.inl e))
  tip_live := G.flip_survives hs
  rev_live i hi := mt (h.action.lost_swap hs i).mp hi

def auto (B : Set A.V) {R : Set A.E} (hs : A.H.Symm R)
    (hl : Corners.Inv L {i | ¬ A.H.lost B R i}) (a : L) : (G.deck h B hs).Auto where
  φ := MulAction.toPerm a
  ψ := MulAction.toPerm a
  atV := h.action.base a
  rev := h.action.swap a
  tip := h.action.flip a
  live := hl a

end Assembly
end LinearTest.Repair.Source

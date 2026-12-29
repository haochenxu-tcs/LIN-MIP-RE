import Advance.LocalExtend

/-! P §5. The expansion is on X, the original component. Free actions,
repairs and codes are on Y. The panel generators need only be close on the
embedded component, and expansion of Y is never posited. -/
noncomputable section
namespace LinearTest.PanelRepair
open Finset BitGame Character Equiv Repair Filter ExpanderMass
open scoped BigOperators Classical Topology
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 420000
attribute [local instance] Atlas.sourceF

namespace Template
open Atlas Repair.Flags Pruning
attribute [local instance] Atlas.sourceV Atlas.sourceE Atlas.sourceEdges
variable {p m : ℕ} [Fact p.Prime] {δ η : ℝ}
    {Q : Type} [Fintype Q] [Nonempty Q] (D : Template p Q)
    {L Y : ℕ → Type} [∀ n, CommGroup (L n)] [∀ n, Fintype (L n)]
    [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)]
    (U : ∀ i n, D.J i → Equiv.Perm (Y n)) {I : Type} [Fintype I]
    (A : ∀ n, Free (L n) (Y n))

variable {X : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
    {e : ∀ n, X n ↪ Y n} (V : ∀ i n, D.J i → Perm (X n))
    (hu : ∀ i h, PanelEdits.Close e (fun n => U i n h) (fun n => V i n h))
    (he : FullRange e)


def liftAction {B Z : Type} [Group B] (a : Free B Z) (Q : Type) : MulAction B (Z × Q) where
  smul b z := (a.act b z.1,z.2)
  one_smul z := Prod.ext (a.one _) rfl
  mul_smul b c z := Prod.ext (a.mul b c _) rfl

include hu he
theorem corrected_padded (hp : Sufficient m p δ η)
    (hd : ∀ i, p ≤ Fintype.card (D.U i) ∧ Fintype.card (D.U i) ≤ p^m)
    (hc : ∀ i n a h x, U i n h ((A n).act a x) = (A n).act a (U i n h x))
    (ht : ∀ i h k, Tendsto (fun n => density
      {x | V i n h (V i n k x) ≠ V i n (h*k) x}) atTop (𝓝 0))
    (hm : D.Common V)
    (σ : ∀ n, I → Perm (X n))
    {h : ℝ} (hh : 0 < h) (hexp : ∀ n, Expands (σ n) h)
    (τ : ∀ n, I → X n → Perm Q) (w : I → List D.Letter)
    (hw : ∀ i, Tendsto (fun n => density
      {x : X n × Q | PanelEdits.evaluate (D.read V) (w i) n x ≠ (σ n i x.1, τ n i x.1 x.2)})
      atTop (𝓝 0)) :
    D.Corrects U A (lower (1/Real.sqrt p) η / (2*(Fintype.card Q:ℝ))) := by
  letI : ∀ n, MulAction (L n) (Y n × Q) := fun n => liftAction (A n) Q
  have hb : ∀ n (a : L n) (x : Y n × Q), a • x = ((A n).act a x.1,x.2) := fun _ _ _ => rfl
  obtain ⟨P,hP,hr⟩ := D.realize_reads U A hb hc
    (D.move_product U V hu he ht) (D.move_common U V hu he hm)
  choose R hR hnear using hP.moves
  have hs (n : ℕ) (i : Fin 3) :
      p ≤ Fintype.card ((P n).j i).U ∧ Fintype.card ((P n).j i).U ≤ p^m := by
    rw [hP.size]
    exact hd i
  have hid (j : Fin 3) : PanelEdits.Close (FullRange.prod e Q) (fun n => (P n).label j) 1 :=
    (he.paired Q).restrict (s := fun n => {x | (P n).label j x ≠ x})
      (label_limit P hP.glue j)
  refine D.from_chamber U A hb P hP hr
    (punctured_from_generators (fun n => (P n).source) L (fun n => (P n).copies (hP.reversal n))
    hp (fun n => (P n).assembly (hs n)) (fun n => (P n).transports)
    (mask_limit P hP.reversal hP.glue) (FullRange.prod e Q) (he.paired Q) hid
    (fun j => j.1.1) (fun j => j.1.2) (fun n k => R k n) ?_ (D.read V) ?_ σ hh hexp τ w hw)
  · intro n i x
    exact ((P n).orbit i.1 x (R i n x)).mpr (hR i n x)
  · intro k
    exact (he.paired Q).adjust (D.close_raw U V hu k.1.1 (D.translation k.1 k.2)) (hnear k)

end Template
end LinearTest.PanelRepair

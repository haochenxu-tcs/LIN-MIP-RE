import Recovery.MassTransports
import Recovery.MassMask
import Recovery.MassGenerators
import Recovery.GeoAtlas

/-!
# P 4.2 on the original three labelled copies

All original flag geometry, the malformed mask, and the auxiliary
actions are constructed in this file's dependencies. In the expander
application the only small errors needed here are those of the gluing
bijections, the individual repaired panel permutations and the fixed
words used to witness expansion.
-/
noncomputable section
namespace LinearTest.PanelRepair.Atlas
open Finset Pruning Repair Repair.Flags Filter ExpanderMass
open scoped Topology Classical

attribute [local instance] sourceF sourceV sourceE sourceEdges

variable {p m q : ℕ} [Fact p.Prime] {δ η : ℝ}
    {L X : ℕ → Type} [∀ n, Group (L n)] [∀ n, Fintype (L n)]
    [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)] [∀ n, MulAction (L n) (X n)]
    {I : Type}

/-- The panel action in the distinguished copy is obtained by
conjugating each translation along its designated gluing. -/
theorem measured (P : ∀ n, Atlas p (L n) (X n))
    (hp : Sufficient m p δ η) (hq : 0 < q)
    (hd : ∀ n i, p ≤ Fintype.card ((P n).j i).U ∧ Fintype.card ((P n).j i).U ≤ p^m)
    (hr : ∀ n, (P n).rev = exchange)
    (hmask : Tendsto (fun n => (P n).geometry.error) atTop (𝓝 0))
    (k : I → Tag) (R : ∀ n, I → Equiv.Perm (X n))
    (hmove : ∀ n i x, ∃ d, (P n).move (k i) d x = R n i x)
    (hm : Corners.MeasuredFloor
      (fun n i => ((P n).copies (hr n)).move (k i).1 (R n i)) q) :
    ChamberConclusion (fun n => (P n).source) L m q δ η := by
  refine punctured_from_measured (fun n => (P n).source) L (fun n => (P n).copies (hr n))
    (fun n i => ((P n).copies (hr n)).move (k i).1 (R n i)) hp hq
    (fun n => (P n).assembly (hd n)) (fun n => (P n).transports) hmask ?_ hm
  intro n i
  exact ⟨(k i).1,(k i).2,R n i,rfl,fun z =>
    ((P n).orbit (k i) z (R n i z)).mpr (hmove n i z)⟩

variable {Y : ℕ → Type} [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)]
    {Q K : Type} [Fintype Q] [Nonempty Q] [Fintype I] [∀ n, MulAction (L n) (Y n × Q)]

/-- Expander version on the exact unpadded product of P p. 16.
No invariant-measure or cut hypothesis occurs here. -/
theorem expander (P : ∀ n, Atlas p (L n) (Y n × Q))
    (hp : Sufficient m p δ η)
    (hd : ∀ n i, p ≤ Fintype.card ((P n).j i).U ∧ Fintype.card ((P n).j i).U ≤ p^m)
    (hr : ∀ n, (P n).rev = exchange)
    (hg : ∀ u, Tendsto (fun n => density {x | (P n).glue u x ≠ x}) atTop (𝓝 0))
    (k : K → Tag) (R : ∀ n, K → Equiv.Perm (Y n × Q))
    (hmove : ∀ n i x, ∃ d, (P n).move (k i) d x = R n i x)
    (S : ∀ n, K → Equiv.Perm (Y n × Q))
    (hed : ∀ i, Tendsto (fun n => density {x | R n i x ≠ S n i x}) atTop (𝓝 0))
    (σ : ∀ n, I → Equiv.Perm (Y n))
    {h : ℝ} (hc : 0 < h) (hexp : ∀ n, Expands (σ n) h)
    (τ : ∀ n, I → Y n → Equiv.Perm Q)
    (w : I → List K)
    (hw : ∀ i, Tendsto (fun n => density
      {x : Y n × Q | PanelEdits.evaluate S (w i) n x ≠ (σ n i x.1, τ n i x.1 x.2)})
      atTop (𝓝 0)) :
    ChamberConclusion (fun n => (P n).source) L m (Fintype.card Q) δ η := by
  refine punctured_from_generators (fun n => (P n).source) L (fun n => (P n).copies (hr n))
    hp (fun n => (P n).assembly (hd n)) (fun n => (P n).transports) (mask_limit P hr hg)
    (fun n => Function.Embedding.refl (Y n × Q)) ?_ (fun j => label_limit P hg j)
    (fun i => (k i).1) (fun i => (k i).2) R ?_ S hed σ hc hexp τ w hw
  · simp [density,points]
  · intro n i x
    exact ((P n).orbit (k i) x (R n i x)).mpr (hmove n i x)

end LinearTest.PanelRepair.Atlas

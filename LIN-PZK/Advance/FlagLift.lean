import Advance.FlagBundle

/-! From the chamber theorem to coordinates with exactly the interface
needed by the bit decoder. The restriction, linear code and group action
are selected before the scalar word. -/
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


def Corrects (c : ℝ) : Prop :=
  0 < c ∧ ∃ S : ∀ n, Slice (Y n) (L n) p, (∀ n, (S n).Valid (A n) c) ∧
    Tendsto (fun n => (S n).retained) atTop (𝓝 1) ∧
    ∀ f : ∀ n, Y n → ZMod p, D.GoodInput U f →
      ∃ g : ∀ n, Fin (S n).size → ZMod p, (∀ n, g n ∈ (S n).code) ∧
        Tendsto (fun n => repair ((S n).decode id (g n)) (f n)) atTop (𝓝 0)

variable [∀ n, MulAction (L n) (Y n × Q)]
    (hb : ∀ n (a : L n) (x : Y n × Q), a • x = ((A n).act a x.1,x.2))
include hb

theorem from_chamber (P : ∀ n, Atlas p (L n) (Y n × Q)) (hP : D.Tracks U P)
    (hr : D.Reads U P)
    (h : ChamberConclusion (fun n => (P n).source) L m (Fintype.card Q) δ η) :
    D.Corrects U A (lower (1/Real.sqrt p) η / (2*(Fintype.card Q:ℝ))) := by
  let q := Fintype.card Q
  let c := lower (1/Real.sqrt p) η / (2*(q:ℝ))
  obtain ⟨C,_,ha,hd,_,hc,hw,hfix⟩ := h
  let S := fun n => (P n).slice (C n) q (ha n) c
  refine ⟨hc,S,fun n => (P n).valid (C n) q (ha n) c (A n) (hb n) (hw n),hd,?_⟩
  intro f hf
  have rates := Atlas.lift_rates P (fun n => f n ∘ Prod.fst) hP.glue (D.track_rates U P hr f hf)
  obtain ⟨g,hg,he⟩ := hfix _ rates.1 rates.2
  have hcorr := fun n => (P n).correct (C n) q (ha n) c (f n) (g n) (hg n)
  exact ⟨fun n => (C n).encode q (g n),fun n => (hcorr n).1,
    he.congr' (Eventually.of_forall fun n => (hcorr n).2.symm)⟩

theorem corrected_expander (hp : Sufficient m p δ η)
    (hd : ∀ i, p ≤ Fintype.card (D.U i) ∧ Fintype.card (D.U i) ≤ p^m)
    (hc : ∀ i n a h x, U i n h ((A n).act a x) = (A n).act a (U i n h x))
    (ht : ∀ i h k, Tendsto (fun n => density
      {x | U i n h (U i n k x) ≠ U i n (h*k) x}) atTop (𝓝 0))
    (hm : D.Common U)
    (σ : ∀ n, I → Equiv.Perm (Y n))
    {h : ℝ} (hh : 0 < h) (hexp : ∀ n, Expands (σ n) h)
    (τ : ∀ n, I → Y n → Equiv.Perm Q) (w : I → List D.Letter)
    (hw : ∀ i, Tendsto (fun n => density
      {x : Y n × Q | PanelEdits.evaluate (D.read U) (w i) n x ≠ (σ n i x.1, τ n i x.1 x.2)})
      atTop (𝓝 0)) :
    D.Corrects U A (lower (1/Real.sqrt p) η / (2*(Fintype.card Q:ℝ))) := by
  obtain ⟨P,hP,hr⟩ := D.realize_reads U A hb hc ht hm
  choose R hR he using hP.moves
  refine D.from_chamber U A hb P hP hr (Atlas.expander P hp ?_ hP.reversal hP.glue Sigma.fst
    (fun n k => R k n) (fun n k => hR k n) (D.read U) he σ hh hexp τ w hw)
  intro n i
  rw [hP.size]
  exact hd i

end Template
end LinearTest.PanelRepair

import Advance.FlagLift
/-! Nonvanishing of a corrected vector on each sequence of signal cells.
The code action and all constants are fixed before the word is given. -/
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

variable {c : ℝ}

theorem Corrects.active (h : D.Corrects U A c) :
    ∃ S : ∀ n, Slice (Y n) (L n) p, (∀ n, (S n).Valid (A n) c) ∧
      Tendsto (fun n => (S n).retained) atTop (𝓝 1) ∧
    ∀ f : ∀ n, Y n → ZMod p, D.GoodInput U f →
      ∃ g : ∀ n, Fin (S n).size → ZMod p, (∀ n, g n ∈ (S n).code) ∧
        Tendsto (fun n => repair ((S n).decode id (g n)) (f n)) atTop (𝓝 0) ∧
        ∀ b : ℝ, 0 < b → ∀ᶠ n in atTop, b ≤ (𝔼 y, ind (f n y ≠ 0)) →
          (0 < (S n).size ∧ g n ≠ 0) := by
  obtain ⟨_,S,hs,hd,hr⟩ := h
  refine ⟨S,hs,hd,?_⟩
  intro f hf
  obtain ⟨g,hg,he⟩ := hr f hf
  refine ⟨g,hg,he,?_⟩
  intro b hb
  have hlim := (hd.const_sub (1:ℝ)).add he
  rw [sub_self,zero_add] at hlim
  filter_upwards [hd.eventually (lt_mem_nhds zero_lt_one), hlim.eventually_lt_const hb]
    with n hn hn' hfn
  exact ⟨(hs n).size hn,(S n).valid_signal (hs n) (f n) (g n) hn (hn'.trans_le hfn)⟩

/-- Forgetting auxiliary shifts while preserving the three actual pair tables.
Used to isolate the local code test from the separate transport problem. -/
def unitFree (X : Type) : Free Unit X where
  act _ x := x
  one _ := rfl
  mul _ _ _ := rfl
  inj _ _ _ _ := Subsingleton.elim _ _

theorem bare (hp : Sufficient m p δ η)
    (hd : ∀ i, p ≤ Fintype.card (D.U i) ∧ Fintype.card (D.U i) ≤ p^m)
    (ht : ∀ i h k, Tendsto (fun n => density
      {x | U i n h (U i n k x) ≠ U i n (h*k) x}) atTop (𝓝 0))
    (hm : D.Common U)
    (σ : ∀ n, I → Equiv.Perm (Y n))
    {h : ℝ} (hh : 0 < h) (hexp : ∀ n, Expands (σ n) h)
    (τ : ∀ n, I → Y n → Equiv.Perm Q) (w : I → List D.Letter)
    (hw : ∀ i, Tendsto (fun n => density
      {x : Y n × Q | PanelEdits.evaluate (D.read U) (w i) n x ≠ (σ n i x.1, τ n i x.1 x.2)})
      atTop (𝓝 0)) :
    D.Corrects U (fun n => unitFree (Y n)) (lower (1/Real.sqrt p) η / (2*(Fintype.card Q:ℝ))) := by
  letI : ∀ n, MulAction Unit (Y n × Q) := fun n =>
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  exact D.corrected_expander U (fun n => unitFree (Y n)) (fun _ _ _ => rfl)
    hp hd (fun _ _ _ _ _ => rfl) ht hm σ hh hexp τ w hw

end Template
end LinearTest.PanelRepair

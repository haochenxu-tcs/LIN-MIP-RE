import Recovery.MassRecovery
import Recovery.MassPhysical

/-!
# The corrected punctured-chamber theorem from approximate pair actions

For P pp. 15–16, the expanding permutations act on the base. Their
lifts need only agree asymptotically with fixed words of original panel
generators. Every pair multiplication identity has its own o(1) defect.
No permutation-stability assumption is made on the structural group.
The resulting code and restriction are chosen before any input word.
-/
noncomputable section
namespace LinearTest.PanelRepair.Template
open Atlas Repair Repair.Flags Pruning Filter ExpanderMass
open scoped Classical Topology

attribute [local instance] Atlas.sourceF Atlas.sourceV Atlas.sourceE Atlas.sourceEdges

variable {p m : ℕ} [Fact p.Prime] {δ η : ℝ}
    {Q : Type} [Fintype Q] [Nonempty Q] (D : Template p Q)
    {L Y : ℕ → Type} [∀ n, Group (L n)] [∀ n, Fintype (L n)]
    [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)] [∀ n, MulAction (L n) (Y n × Q)]
    (U : ∀ i n, D.J i → Equiv.Perm (Y n)) {I : Type} [Fintype I]

theorem from_tables (hp : Sufficient m p δ η)
    (hd : ∀ i, p ≤ Fintype.card (D.U i) ∧ Fintype.card (D.U i) ≤ p^m)
    (A : ∀ n, Free (L n) (Y n))
    (hb : ∀ n (a : L n) (x : Y n × Q), a • x = ((A n).act a x.1,x.2))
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
    ∃ P : ∀ n, Atlas p (L n) (Y n × Q), D.Tracks U P ∧
      ChamberConclusion (fun n => (P n).source) L m (Fintype.card Q) δ η := by
  obtain ⟨P,hP⟩ := D.realize U A hb hc ht hm
  choose R hR he using hP.moves
  refine ⟨P,hP,Atlas.expander P hp ?_ hP.reversal hP.glue Sigma.fst
    (fun n k => R k n) (fun n k => hR k n) (D.read U) he σ hh hexp τ w hw⟩
  intro n i
  rw [hP.size]
  exact hd i

end LinearTest.PanelRepair.Template
